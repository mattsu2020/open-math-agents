import OMAStatements.S_mo_182409

/-! Compactly supported probability measure whose Laplace transform has zeros with dense real parts. -/

open OMA.S_mo_182409 MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

private lemma exp_bd (z : ℂ) {x R : ℝ} (hx : |x| ≤ 1) (hz : |z.re| ≤ R) :
    ‖Complex.exp (z * x)‖ ≤ Real.exp R := by
  rw [Complex.norm_exp, Real.exp_le_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  exact (le_abs_self _).trans <| (abs_mul _ _).trans_le <|
    (mul_le_mul_of_nonneg_left hx (abs_nonneg _)).trans (by simpa using hz)

private lemma int_tr (μ : Measure ℝ) [IsFiniteMeasure μ] (hh : ∀ᵐ x ∂μ, |x| ≤ 1) (z : ℂ) :
    Integrable (fun x : ℝ => Complex.exp (z * x)) μ :=
  Integrable.of_bound (C := Real.exp |z.re|) (by fun_prop) (hh.mono fun _ hx => exp_bd z hx le_rfl)

theorem OMA.solution : type_of% @OMA.S_mo_182409.main := by
  constructor
  · let q (n : ℕ) : ℚ := (Encodable.decode n).getD 0
    let r (n : ℕ) : ℝ := q n
    let w (i : ℕ) : ℝ := (1 / 2 : ℝ) ^ i / 2
    let jump (i : ℕ) (b : Bool) : ℝ := if b then w i else 0
    let total (ω : ℕ → Bool) : ℝ := ∑' i, jump i (ω i)
    have hw_pos (i : ℕ) : 0 < w i := by positivity
    have hj_rng (i : ℕ) (b : Bool) : 0 ≤ jump i b ∧ jump i b ≤ w i := by cases b <;> simp [jump, (hw_pos i).le]
    have hj_m (i : ℕ) : Measurable (fun ω : ℕ → Bool => jump i (ω i)) :=
      (measurable_of_countable (jump i)).comp (measurable_pi_apply i)
    have hw_sum : HasSum w 1 := by
      simpa only [div_self (by norm_num : (2 : ℝ) ≠ 0)] using hasSum_geometric_two.div_const (2 : ℝ)
    have hj_sum (ω : ℕ → Bool) : Summable (fun i => jump i (ω i)) :=
      hw_sum.summable.of_nonneg_of_le (fun i => (hj_rng i _).1) (fun i => (hj_rng i _).2)
    have htot_m : Measurable total := Measurable.tsum hj_m
    have htot_rng (ω : ℕ → Bool) : total ω ∈ Icc (0 : ℝ) 1 :=
      ⟨tsum_nonneg fun i => (hj_rng i _).1,
        ((hj_sum ω).tsum_le_tsum (fun i => (hj_rng i _).2) hw_sum.summable).trans_eq hw_sum.tsum_eq⟩
    let prob (i : ℕ) : unitInterval := ⟨1 / (1 + Real.exp (r i * w i)),
      ⟨by positivity, (div_le_one (by positivity)).2 (by linarith [Real.exp_pos (r i * w i)])⟩⟩
    let bitLaw (i : ℕ) : Measure Bool := bernoulliMeasure true false (prob i)
    haveI (i : ℕ) : IsProbabilityMeasure (bitLaw i) :=
      inferInstanceAs (IsProbabilityMeasure (bernoulliMeasure true false (prob i)))
    let P := Measure.infinitePi bitLaw
    haveI : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi bitLaw))
    let μ := P.map total
    have hμ : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map htot_m.aemeasurable
    have hh : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1 :=
      (ae_map_iff htot_m.aemeasurable measurableSet_Icc).2 (.of_forall htot_rng)
    have hb : ∀ᵐ x ∂μ, |x| ≤ 1 := hh.mono fun _ hx => (abs_of_nonneg hx.1).le.trans hx.2
    have hzero (i : ℕ) : transform μ ⟨r i, Real.pi / w i⟩ = 0 := by
      let z : ℂ := ⟨r i, Real.pi / w i⟩
      let ps (n : ℕ) (ω : ℕ → Bool) : ℝ := ∑ j ∈ Finset.range n, jump j (ω j)
      have hconv : Tendsto (fun n => ∫ ω, Complex.exp (z * (ps n ω : ℂ)) ∂P) atTop (𝓝 (transform μ z)) := by
        rw [transform, show μ = P.map total from rfl, integral_map htot_m.aemeasurable (by fun_prop)]
        refine tendsto_integral_of_dominated_convergence (fun _ => Real.exp |z.re|)
          (fun n => (Complex.continuous_exp.measurable.comp (measurable_const.mul
            (Complex.continuous_ofReal.measurable.comp (Finset.measurable_fun_sum _ fun j _ => hj_m j)))).aestronglyMeasurable)
          (integrable_const _) (fun n => .of_forall fun ω => exp_bd z (by
            rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => (hj_rng j _).1)]
            exact ((hj_sum ω).sum_le_tsum _ fun j _ => (hj_rng j _).1).trans (htot_rng ω).2) le_rfl)
          (.of_forall fun ω => Complex.continuous_exp.continuousAt.tendsto.comp
            (tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp (hj_sum ω).hasSum.tendsto_sum_nat)))
      refine tendsto_nhds_unique hconv (Filter.EventuallyEq.tendsto ?_)
      filter_upwards [eventually_gt_atTop i] with n hn
      let s := Finset.range n
      let v (j : s) (b : Bool) := Complex.exp (z * (jump j.1 b : ℂ))
      have fac (ω : ℕ → Bool) : Complex.exp (z * (ps n ω : ℂ)) = ∏ j : s, v j (s.restrict ω j) := by
        dsimp only [ps]; push_cast; rw [Finset.mul_sum, Complex.exp_sum,
          ← Finset.prod_coe_sort s fun j => Complex.exp (z * (jump j (ω j) : ℂ))]; rfl
      simp_rw [fac]
      rw [show P = Measure.infinitePi bitLaw from rfl,
        integral_restrict_infinitePi (μ := bitLaw) (s := s)
          (f := fun y : (j : s) → Bool => ∏ j : s, v j (y j))
          (measurable_of_countable _).aestronglyMeasurable,
        integral_fintype_prod_eq_prod v]
      refine Finset.prod_eq_zero (i := ⟨i, Finset.mem_range.2 hn⟩) (Finset.mem_univ _) ?_
      have hz : z * (w i : ℂ) = (r i * w i : ℝ) + Real.pi * Complex.I := by
        apply Complex.ext <;> simp [z, Complex.mul_re, Complex.mul_im, (hw_pos i).ne']
      dsimp only [bitLaw]; rw [integral_bernoulliMeasure]
      simp only [v, jump, ↓reduceIte, Bool.false_eq_true, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
        hz, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg, mul_one, ← Complex.ofReal_exp, ← Complex.ofReal_neg,
        Complex.real_smul, ← Complex.ofReal_mul]
      rw [← Complex.ofReal_add, ← Complex.ofReal_zero]
      congr 1; dsimp [prob]; field_simp; ring
    have hall : integrableExpSet id μ = univ := by
      ext t; simp only [mem_univ, iff_true]
      change Integrable (fun x : ℝ => Real.exp (t * x)) μ
      simpa [Complex.norm_exp, Complex.mul_re] using (int_tr μ hb (t : ℂ)).norm
    have hr (s : ℚ) : ∃ z : ℂ, z.re = s ∧ transform μ z = 0 := by
      obtain ⟨n, hn⟩ := Encodable.surjective_decode_getD ℚ 0 s
      exact ⟨⟨r n, Real.pi / w n⟩, congrArg (fun x : ℚ => (x : ℝ)) hn, hzero n⟩
    refine ⟨μ, hμ, hh, int_tr μ hb,
      show Differentiable ℂ (complexMGF id μ) from
        differentiableOn_univ.1 (by simpa [hall] using differentiableOn_complexMGF (X := id) (μ := μ)),
      fun z => by simpa [transform] using norm_integral_le_of_norm_le_const (hb.mono fun _ hx => exp_bd z hx le_rfl),
      hr, fun a b hab => ?_⟩
    obtain ⟨s, has, hsb⟩ := exists_rat_btwn hab
    obtain ⟨z, hz, hv⟩ := hr s
    exact ⟨z, hz.symm ▸ has, hz.symm ▸ hsb, hv⟩
  · intro μ _ hh R _ hd z hz h
    let g (x : ℝ) := Complex.exp (z * x)
    have hsum := integral_add_compl (μ := μ) (s := ({0} : Set ℝ)) (by measurability) (int_tr μ hh z)
    have hnorm := norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top μ ({0} : Set ℝ)ᶜ)
      ((ae_restrict_of_ae hh).mono fun _ hx => exp_bd z hx hz)
    change (∫ x, g x ∂μ) = 0 at h
    change (∫ x in ({0} : Set ℝ), g x ∂μ) + (∫ x in ({0} : Set ℝ)ᶜ, g x ∂μ) = ∫ x, g x ∂μ at hsum
    rw [h, integral_singleton] at hsum
    have hr : ∫ x in ({0} : Set ℝ)ᶜ, g x ∂μ = -(μ.real {0} : ℂ) := by
      simpa [g, Complex.real_smul] using eq_neg_of_add_eq_zero_right hsum
    rw [hr, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg,
      measureReal_compl (by measurability)] at hnorm
    exact not_le_of_gt hd (by simpa using hnorm)
