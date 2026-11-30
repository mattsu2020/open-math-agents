import OMAStatements.S_mo_61882

/-! Disproof of MO 61882 via shifted `exp(1/z)` on a 4-color cover of the punctured unit disk. -/

open Filter Metric Set
open scoped Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_61882.main) := by
  classical
  intro h
  let F (z : ℂ) : ℂ := Complex.exp z⁻¹
  let dF (z : ℂ) : ℂ := -(Complex.exp z⁻¹) / z ^ 2
  let disk : Set ℂ := ball 0 1 \ {0}
  let cell (j : Fin 4) (a : ℤ × ℤ) : Set ℂ :=
    {z ∈ disk | |z⁻¹.re - (2 * (a.1 : ℝ) + (j.1 / 2 : ℕ))| < 3 / 4 ∧
                |z⁻¹.im - (2 * (a.2 : ℝ) + (j.1 % 2 : ℕ))| < 3 / 4}
  let U (j : Fin 4) : Set ℂ := ⋃ a : ℤ × ℤ, cell j a
  have hcell_open (j : Fin 4) (a : ℤ × ℤ) : IsOpen (cell j a) := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hz, hre, him⟩
    have hi : ContinuousAt (fun x : ℂ => x⁻¹) z := continuousAt_inv₀ hz.2
    filter_upwards [(isOpen_ball.sdiff isClosed_singleton).mem_nhds hz,
      (((Complex.continuous_re.continuousAt.comp hi).sub continuousAt_const).abs).eventually_lt continuousAt_const hre,
      (((Complex.continuous_im.continuousAt.comp hi).sub continuousAt_const).abs).eventually_lt continuousAt_const him]
      with w hw hwr hwi using ⟨hw, hwr, hwi⟩
  have huniq {j : Fin 4} {a b : ℤ × ℤ} {z : ℂ} (ha : z ∈ cell j a) (hb : z ∈ cell j b) : a = b := by
    have h1 {p q : ℤ} {u v : ℝ} (hp : |u - (2 * (p : ℝ) + v)| < 3 / 4) (hq : |u - (2 * (q : ℝ) + v)| < 3 / 4) : p = q := by
      rw [abs_lt] at hp hq
      exact le_antisymm (Int.lt_add_one_iff.1 (by exact_mod_cast (by linarith : (p : ℝ) < q + 1)))
        (Int.lt_add_one_iff.1 (by exact_mod_cast (by linarith : (q : ℝ) < p + 1)))
    exact Prod.ext (h1 ha.2.1 hb.2.1) (h1 ha.2.2 hb.2.2)
  have hcover : (⋃ j : Fin 4, U j) = disk := by
    ext z; constructor
    · simp only [mem_iUnion, U]; rintro ⟨_, _, ha⟩; exact ha.1
    · intro hz
      have hcc (x : ℝ) : ∃ (a : ℤ) (c : ℕ), c < 2 ∧ |x - (2 * (a : ℝ) + c)| < 3 / 4 := by
        let t := ⌊x + 1 / 2⌋
        refine ⟨t / 2, (t % 2).toNat, by omega, ?_⟩
        have ht : (t : ℝ) = 2 * ((t / 2 : ℤ) : ℝ) + ((t % 2).toNat : ℕ) := by
          exact_mod_cast (by omega : t = 2 * (t / 2) + ((t % 2).toNat : ℤ))
        rw [← ht, abs_lt]
        have hl : (t : ℝ) ≤ x + 1 / 2 := Int.floor_le _
        have hu : x + 1 / 2 < (t : ℝ) + 1 := Int.lt_floor_add_one _
        exact ⟨by linarith, by linarith⟩
      obtain ⟨a, c1, hc1, hre⟩ := hcc z⁻¹.re
      obtain ⟨b, c2, hc2, him⟩ := hcc z⁻¹.im
      refine mem_iUnion.2 ⟨⟨2 * c1 + c2, by omega⟩, mem_iUnion.2 ⟨(a, b), hz, ?_, ?_⟩⟩
      · simpa [show (2 * c1 + c2) / 2 = c1 by omega] using hre
      · simpa [show (2 * c1 + c2) % 2 = c2 by omega] using him
  let rad (m : ℕ) : ℝ := Real.exp (2 * (((Encodable.decode (α := ℤ × ℤ) m).getD (0, 0)).1 : ℝ) + 2)
  let ep (m : ℕ) : ℝ := ∑ k ∈ Finset.range m, 2 * rad k
  let sh (a : ℤ × ℤ) : ℂ := ((ep (Encodable.encode a) + rad (Encodable.encode a) : ℝ) : ℂ)
  let idx (j : Fin 4) (z : ℂ) : ℤ × ℤ := if h : ∃ a, z ∈ cell j a then h.choose else (0, 0)
  let f (j : Fin 4) (z : ℂ) : ℂ := F z + sh (idx j z)
  have hfeq {j : Fin 4} {a : ℤ × ℤ} {z : ℂ} (hz : z ∈ cell j a) : f j z = F z + sh a := by
    have : idx j z = a := by
      dsimp only [idx]; rw [dif_pos ⟨a, hz⟩]
      exact huniq (Exists.choose_spec (show ∃ b, z ∈ cell j b from ⟨a, hz⟩)) hz
    simp only [f, this]
  have hdf {j : Fin 4} {z : ℂ} (hz : z ∈ U j) : HasDerivAt (f j) (dF z) z := by
    obtain ⟨a, ha⟩ := mem_iUnion.1 hz
    have hF : HasDerivAt F (dF z) z := by
      convert! ((hasDerivAt_id z).inv ha.1.2).cexp using 1; simp [dF, ← mul_div_assoc]
    exact (hF.add_const (sh a)).congr_of_eventuallyEq <|
      Filter.mem_of_superset ((hcell_open j a).mem_nhds ha) fun _ hw => hfeq hw
  have hfinj (j : Fin 4) : InjOn (f j) (U j) := by
    intro x hx y hy hxy
    obtain ⟨a, ha⟩ := mem_iUnion.1 hx
    obtain ⟨b, hb⟩ := mem_iUnion.1 hy
    rw [hfeq ha, hfeq hb] at hxy
    have hbd {a : ℤ × ℤ} {z : ℂ} (hz : z ∈ cell j a) :
        ep (Encodable.encode a) < (F z + sh a).re ∧ (F z + sh a).re < ep (Encodable.encode a + 1) := by
      have hnorm : ‖F z‖ < rad (Encodable.encode a) := by
        rw [Complex.norm_exp]; dsimp only [rad]; rw [Encodable.encodek, Option.getD_some]
        have hj : ((j.1 / 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (show j.1 / 2 ≤ 1 by omega)
        exact Real.exp_lt_exp.2 (by linarith [abs_lt.1 hz.2.1])
      have hb' := abs_lt.1 ((Complex.abs_re_le_norm (F z)).trans_lt hnorm)
      simp only [sh, Complex.add_re, Complex.ofReal_re, ep, Finset.sum_range_succ]
      constructor <;> linarith
    have hmono : Monotone ep := fun _ _ hle =>
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle) fun _ _ _ => by dsimp [rad]; positivity
    have hxa := hbd ha; have hyb := hbd hb; have hr := congrArg Complex.re hxy
    have hab : Encodable.encode a = Encodable.encode b := by
      rcases lt_trichotomy (Encodable.encode a) (Encodable.encode b) with hlt | he | hgt
      · linarith [hmono (Nat.succ_le_of_lt hlt), hxa.2, hyb.1]
      · exact he
      · linarith [hmono (Nat.succ_le_of_lt hgt), hxa.1, hyb.2]
    obtain rfl := Encodable.encode_injective hab
    have heq : Complex.exp x⁻¹ = Complex.exp y⁻¹ := add_right_cancel hxy
    have him : -Real.pi < (x⁻¹ - y⁻¹).im ∧ (x⁻¹ - y⁻¹).im ≤ Real.pi := by
      simp only [Complex.sub_im]
      constructor <;> linarith [abs_lt.1 ha.2.2, abs_lt.1 hb.2.2, Real.pi_gt_three]
    exact inv_injective (sub_eq_zero.1 <| Complex.exp_inj_of_neg_pi_lt_of_le_pi (y := 0) him.1 him.2
      (by simpa using Real.pi_pos) (by simpa using Real.pi_pos.le)
      (by simpa using Complex.exp_eq_exp_iff_exp_sub_eq_one.1 heq))
  obtain ⟨g, ⟨n, hn⟩, hderiv⟩ := h 4 U f (fun j => isOpen_iUnion (hcell_open j)) hcover
    (fun j z hz => (hdf hz).differentiableAt.differentiableWithinAt) hfinj
    (fun j k z hz => (hdf hz.1).deriv.trans (hdf hz.2).deriv.symm)
  have hinv : Tendsto (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_inv_atTop_zero : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0))
  let C := ‖((0 : ℂ) - 0) ^ n • g 0‖ + 1
  have hC := (hn.continuousAt.norm.tendsto.comp hinv).eventually
    (eventually_lt_nhds (lt_add_one ‖((0 : ℂ) - 0) ^ n • g 0‖))
  obtain ⟨t, ht, hCt, hbt⟩ := ((eventually_gt_atTop (1 : ℝ)).and
    (hC.and ((tendsto_atTop.1 (Real.tendsto_exp_div_pow_atTop n)) (C + 1)))).exists
  have ht0 : 0 < t := by linarith
  let z : ℂ := ((t⁻¹ : ℝ) : ℂ)
  have hz : z ∈ disk := ⟨by
    change dist z 0 < 1; rw [dist_zero_right]
    simpa [z, abs_of_pos ht0] using inv_lt_one_of_one_lt₀ ht, by simpa [z] using ht0.ne'⟩
  have hgz : g z = dF z := by
    rw [← hcover] at hz; obtain ⟨j, hj⟩ := mem_iUnion.1 hz
    exact (hderiv j z hj).trans (hdf hj).deriv
  have hnorm : ‖(z - 0) ^ n • g z‖ = Real.exp t / t ^ n * t ^ 2 := by
    rw [hgz]
    simp [dF, z, Complex.norm_exp, abs_of_pos ht0, inv_pow, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
  change ‖(z - 0) ^ n • g z‖ < C at hCt
  rw [hnorm] at hCt
  have hle : Real.exp t / t ^ n ≤ Real.exp t / t ^ n * t ^ 2 := by
    simpa using mul_le_mul_of_nonneg_left (by nlinarith : (1 : ℝ) ≤ t ^ 2) (by positivity : 0 ≤ Real.exp t / t ^ n)
  linarith
