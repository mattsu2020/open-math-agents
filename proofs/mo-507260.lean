import OMAStatements.S_mo_507260

/-! Finite-difference lower bound for smooth extensions of the alternating sequence. -/

open OMA.S_mo_507260 Set Function

private lemma diff_deriv {N h : ℝ} (hh : 0 ≤ h) (m : ℕ) {f g : ℝ → ℝ}
    (hd : ∀ t ∈ Icc 0 N, HasDerivWithinAt f (g t) (Icc 0 N) t) :
    ∀ t ∈ Icc 0 (N - m * h), HasDerivWithinAt ((fwdDiff h)^[m] f) (((fwdDiff h)^[m] g) t) (Icc 0 (N - m * h)) t := by
  induction m with
  | zero => simpa using hd
  | succ m ih =>
    intro t ht
    have hsub : Icc 0 (N - ((m + 1 : ℕ) : ℝ) * h) ⊆ Icc 0 (N - m * h) := fun y hy =>
      ⟨hy.1, by have := hy.2; push_cast at this; linarith⟩
    have hsh : MapsTo (fun y : ℝ => y + h) (Icc 0 (N - ((m + 1 : ℕ) : ℝ) * h)) (Icc 0 (N - m * h)) := fun y hy =>
      ⟨add_nonneg hy.1 hh, by have := hy.2; push_cast at this; linarith⟩
    have hn := ((ih (t + h) (hsh ht)).comp t ((hasDerivWithinAt_id _ _).add_const h) hsh).sub
      ((ih t (hsub ht)).mono hsub)
    rw [iterate_succ_apply', iterate_succ_apply']
    change HasDerivWithinAt (fun z => (fwdDiff h)^[m] f (z + h) - (fwdDiff h)^[m] f z)
      ((fwdDiff h)^[m] g (t + h) - (fwdDiff h)^[m] g t) _ _
    simpa only [comp_def, Pi.sub_def, id_eq, mul_one] using hn

private lemma analytic_diff {N x h L : ℝ} (k : ℕ) (f : ℝ → ℝ) (hN : 0 < N)
    (hf : ContDiffOn ℝ k f (Icc 0 N))
    (hl : ∀ u ∈ Icc 0 N, ∀ v ∈ Icc 0 N,
      |iteratedDerivWithin k f (Icc 0 N) u - iteratedDerivWithin k f (Icc 0 N) v| ≤ L * |u - v|)
    (hh : 0 ≤ h) (hx : 0 ≤ x) (hend : x + (k + 1) * h ≤ N) :
    |(fwdDiff h)^[k + 1] f x| ≤ h ^ (k + 1) * L := by
  induction k generalizing x f with
  | zero =>
    simp only [Nat.cast_zero, zero_add, one_mul] at hend
    simpa [fwdDiff, abs_of_nonneg hh, mul_comm] using hl (x + h) ⟨by linarith, hend⟩ x ⟨hx, by linarith⟩
  | succ k ih =>
    by_cases h0 : h = 0
    · subst h; simp [iterate_succ_apply', fwdDiff]
    let p := (fwdDiff h)^[k + 1] f
    let q := (fwdDiff h)^[k + 1] (derivWithin f (Icc 0 N))
    let T := Icc 0 (N - ((k + 1 : ℕ) : ℝ) * h)
    have hp : ∀ t ∈ T, HasDerivWithinAt p (q t) T t :=
      diff_deriv hh _ fun t ht => (hf.differentiableOn (by norm_cast) t ht).hasDerivWithinAt
    have ht : Icc x (x + h) ⊆ T := fun t ht =>
      ⟨hx.trans ht.1, by have := ht.2; push_cast at hend ⊢; linarith⟩
    have hpc : ContinuousOn p (Icc x (x + h)) := ContinuousOn.mono (s := T) (fun t h => (hp t h).continuousWithinAt) ht
    have hd' (t : ℝ) (ht' : t ∈ Ioo x (x + h)) : HasDerivAt p (q t) t :=
      ((hp t (ht (Ioo_subset_Icc_self ht'))).mono ht).hasDerivAt (Icc_mem_nhds ht'.1 ht'.2)
    obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope p q (by linarith [lt_of_le_of_ne hh (Ne.symm h0)]) hpc hd'
    have hc0 := ht (Ioo_subset_Icc_self hc)
    have hbound : |q c| ≤ h ^ (k + 1) * L := ih _ (hf.derivWithin (uniqueDiffOn_Icc hN) (by norm_cast))
      (by simpa only [iteratedDerivWithin_succ'] using hl) hc0.1 (by have h' := hc0.2; change c ≤ N - ((k + 1 : ℕ) : ℝ) * h at h'; push_cast at h'; linarith)
    rw [show x + h - x = h by ring] at he
    rw [iterate_succ_apply']
    change |p (x + h) - p x| ≤ _
    rw [((eq_div_iff h0).1 he).symm, abs_mul, abs_of_nonneg hh]
    calc _ ≤ (h ^ (k + 1) * L) * h := mul_le_mul_of_nonneg_right hbound hh
      _ = _ := by rw [pow_succ h (k + 1)]; ring

private lemma filter_bound (s : ℕ) (f : ℝ → ℝ) (x B : ℝ)
    (h : ∀ j : ℕ, j ≤ 6 * s → |(fwdDiff (1 / 2 : ℝ))^[2 * s] f (x + j / 2)| ≤ B) :
    |(fwdDiff (1 : ℝ))^[4 * s] f x| ≤ 12 ^ s * B := by
  have hcomm (a b : ℝ) : Function.Commute (fwdDiff a : (ℝ → ℝ) → _) (fwdDiff b) := fun g =>
    funext fun y => by simp only [fwdDiff]; rw [show y + a + b = y + b + a by ring]; ring
  induction s generalizing f x with
  | zero => simpa using h 0 (by simp)
  | succ s ih =>
    let st (g : ℝ → ℝ) (y : ℝ) : ℝ :=
      g y + 2 * g (y + 1 / 2) - g (y + 1) - 4 * g (y + 3 / 2) - g (y + 2) + 2 * g (y + 5 / 2) + g (y + 3)
    have hid (g : ℝ → ℝ) (y : ℝ) : (fwdDiff (1 : ℝ))^[4] g y = st ((fwdDiff (1 / 2 : ℝ))^[2] g) y := by
      norm_num [st, iterate_succ_apply', fwdDiff, add_assoc]; ring
    rw [show 4 * (s + 1) = 4 + 4 * s by omega, iterate_add_apply, hid, show 12 ^ (s + 1) * B = 12 * (12 ^ s * B) by ring]
    have hstep (j : ℕ) (hj : j ≤ 6) : |(fwdDiff (1 / 2 : ℝ))^[2] ((fwdDiff (1 : ℝ))^[4 * s] f) (x + j / 2)| ≤ 12 ^ s * B := by
      rw [((hcomm (1 / 2 : ℝ) 1).iterate_iterate 2 (4 * s)) f]
      exact ih _ _ fun i hi => by
        have hb := h (i + j) (by omega)
        rw [show 2 * (s + 1) = 2 * s + 2 by omega, iterate_add_apply] at hb
        convert hb using 2; push_cast; ring
    have h0 := abs_le.1 (hstep 0 (by decide)); have h1 := abs_le.1 (hstep 1 (by decide))
    have h2 := abs_le.1 (hstep 2 (by decide)); have h3 := abs_le.1 (hstep 3 (by decide))
    have h4 := abs_le.1 (hstep 4 (by decide)); have h5 := abs_le.1 (hstep 5 (by decide))
    have h6 := abs_le.1 (hstep 6 (by decide))
    norm_num at h0 h1 h2 h3 h4 h5 h6
    exact abs_le.2 ⟨by dsimp [st]; linarith, by dsimp [st]; linarith⟩

private lemma diff_alt (h d i : ℕ) : (fwdDiff h)^[d] alternating i = ((-1 : ℝ) ^ h - 1) ^ d * (-1) ^ i := by
  induction d generalizing i with
  | zero => simp [alternating]
  | succ d ih =>
    rw [iterate_succ_apply']
    change (fwdDiff h)^[d] alternating (i + h) - (fwdDiff h)^[d] alternating i = _
    rw [ih, ih, pow_add, pow_succ]; ring

theorem OMA.solution : type_of% @OMA.S_mo_507260.main := by
  have hsample (f : ℝ → ℝ) (n : ℕ) (hf : ∀ i : ℕ, 1 ≤ i → i ≤ n → f i = alternating i) :
      ∀ d i : ℕ, 1 ≤ i → i + d ≤ n → (fwdDiff (1 : ℝ))^[d] f i = (fwdDiff (1 : ℕ))^[d] alternating i := by
    intro d; induction d with
    | zero => intro i hi hle; exact hf i hi (by omega)
    | succ d ih =>
      intro i hi hle
      simp only [iterate_succ_apply', fwdDiff]
      rw [← Nat.cast_add_one, ih (i + 1) (by omega) (by omega), ih i hi (by omega)]
  have allBounds (s : ℕ) (hs : 1 ≤ s) :
      discreteBound (2 * s - 1) (4 * s + 1) alternating (4 ^ s) ∧
      (∃ L, extensionBound (2 * s - 1) (4 * s + 1) alternating L) ∧
      ∀ L, extensionBound (2 * s - 1) (4 * s + 1) alternating L → (16 / 3 : ℝ) ^ s ≤ L := by
    refine ⟨?_, ?_, ?_⟩
    · intro i h hi hh _
      rw [show 2 * s - 1 + 1 = 2 * s by omega, diff_alt, abs_mul]
      simp only [abs_pow, abs_neg, abs_one, one_pow, mul_one]
      have hbase : |(-1 : ℝ) ^ h - 1| ≤ 2 := by
        have ht := abs_sub_le ((-1 : ℝ) ^ h) 0 1; norm_num at ht ⊢; exact ht
      calc _ ≤ (2 : ℝ) ^ (2 * s) := pow_le_pow_left₀ (abs_nonneg _) hbase _
        _ = 4 ^ s := by rw [pow_mul]; norm_num
        _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by exact_mod_cast hh))
    · let f (x : ℝ) : ℝ := Real.cos (x * Real.pi)
      have hc : ContDiffOn ℝ ((2 * s - 1) + 1 : ℕ) f (Icc 0 ((4 * s + 1 : ℕ) : ℝ)) := by dsimp [f]; fun_prop
      have hd := (contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin
        (uniqueDiffOn_Icc (by positivity : (0 : ℝ) < (4 * s + 1 : ℕ)))).1 hc
      obtain ⟨L, hL⟩ := hd.2.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
      exact ⟨L, L.coe_nonneg, f, hd.1, fun i _ _ => Real.cos_nat_mul_pi i,
        fun x hx y hy => by simpa [Real.dist_eq] using hL.dist_le_mul x hx y hy⟩
    · rintro L ⟨_, f, hf, hsamp, hder⟩
      have e : 2 * s - 1 + 1 = 2 * s := by omega
      have hh := filter_bound s f 1 ((1 / 2 : ℝ) ^ (2 * s) * L) fun j hj => by
        have hcast : ((2 * s - 1 : ℕ) : ℝ) + 1 = 2 * (s : ℝ) := by exact_mod_cast e
        have hj' : (j : ℝ) ≤ 6 * (s : ℝ) := by exact_mod_cast hj
        simpa only [e] using analytic_diff (N := ((4 * s + 1 : ℕ) : ℝ)) (x := 1 + (j : ℝ) / 2)
          (h := 1 / 2) (L := L) (2 * s - 1) f (by positivity) hf hder (by norm_num) (by positivity)
          (by push_cast; linarith)
      have hhigh : |(fwdDiff (1 : ℝ))^[4 * s] f 1| = 16 ^ s := by
        have hd := hsample f (4 * s + 1) hsamp (4 * s) 1 (by decide) (by omega)
        rw [Nat.cast_one] at hd; rw [hd, diff_alt, abs_mul, abs_pow, pow_mul]; norm_num
      rw [hhigh, show (12 : ℝ) ^ s * ((1 / 2 : ℝ) ^ (2 * s) * L) = 3 ^ s * L by
        rw [pow_mul, ← mul_assoc, ← mul_pow]; norm_num] at hh
      rw [div_pow]; exact (div_le_iff₀ (by positivity)).2 (by linarith)
  refine ⟨allBounds, fun C hC => ?_⟩
  obtain ⟨s, hs⟩ := pow_unbounded_of_one_lt C (by norm_num : 1 < (4 / 3 : ℝ))
  have spos : 1 ≤ s := by
    by_contra! h
    have hs0 : s = 0 := by omega
    simp [hs0] at hs
    linarith
  have hb := allBounds s spos
  have he : C * 4 ^ s < (16 / 3 : ℝ) ^ s := calc
    _ < (4 / 3 : ℝ) ^ s * 4 ^ s := mul_lt_mul_of_pos_right hs (by positivity)
    _ = _ := by rw [← mul_pow]; norm_num
  exact ⟨2 * s - 1, 4 * s + 1, alternating, 4 ^ s, (16 / 3 : ℝ) ^ s - C * 4 ^ s, by omega,
    by positivity, sub_pos.2 he, hb.1, hb.2.1, fun L h => by linarith [hb.2.2 L h]⟩
