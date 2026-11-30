import FormalConjectures.Wikipedia.Kaplansky

/-! Direct finiteness of group algebras in characteristic zero via `ℓ²(G)` and specialization to `ℂ`. -/

noncomputable section

open scoped ENNReal
open MonoidAlgebra

private abbrev Hil (G : Type*) := lp (fun _ : G => ℂ) 2

private def pull {G : Type*} (e : G ≃ G) (f : Hil G) : Hil G :=
  ⟨fun x => f (e x), memℓp_gen <| e.summable_iff.2 <| f.prop.summable (by norm_num)⟩

private def permute {G : Type*} (e : G ≃ G) : Hil G ≃ₗᵢ[ℂ] Hil G :=
  have hle (e : G ≃ G) (f : Hil G) : ‖pull e f‖ ≤ ‖f‖ :=
    lp.norm_le_of_forall_sum_le (by norm_num) (norm_nonneg f) fun s => by
      simpa [pull] using lp.sum_rpow_le_norm_rpow (by norm_num) f (s.map e.toEmbedding)
  { toFun := pull e, invFun := pull e.symm
    left_inv f := lp.ext <| funext fun x => by simp [pull]
    right_inv f := lp.ext <| funext fun x => by simp [pull]
    map_add' _ _ := rfl, map_smul' _ _ := rfl
    norm_map' f := le_antisymm (hle e f) <| by
      have h := hle e.symm (pull e f)
      rwa [show pull e.symm (pull e f) = f from lp.ext <| funext fun x => by simp [pull]] at h }

private theorem complex_direct {G : Type*} [Group G] (a b : MonoidAlgebra ℂ G) (hab : a * b = 1) :
    b * a = 1 := by
  classical
  let delta (g : G) : Hil G := lp.single 2 g 1
  let right (g : G) : Hil G ≃ₗᵢ[ℂ] Hil G := permute (Equiv.mulRight g)
  let leftAct : G →* (Hil G →L[ℂ] Hil G) :=
    { toFun g := (permute (Equiv.mulLeft g⁻¹)).toContinuousLinearEquiv.toContinuousLinearMap
      map_one' := by ext f x; change f (1⁻¹ * x) = f x; simp
      map_mul' g h := by ext f x; change f ((g * h)⁻¹ * x) = f (h⁻¹ * (g⁻¹ * x)); simp [mul_assoc] }
  let reg : MonoidAlgebra ℂ G →ₐ[ℂ] (Hil G →L[ℂ] Hil G) := MonoidAlgebra.lift ℂ _ G leftAct
  have hreg (c : MonoidAlgebra ℂ G) (f : Hil G) (x : G) :
      reg c f x = ∑ s ∈ c.coeff.support, c.coeff s * f (s⁻¹ * x) := by
    simp only [reg, MonoidAlgebra.lift_apply, Finsupp.sum, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply]; rfl
  have hrdelta (g : G) : right g⁻¹ (delta 1) = delta g :=
    lp.ext <| funext fun x => by
      change delta 1 (x * g⁻¹) = delta g x
      simp [delta, Pi.single_apply, mul_inv_eq_one]
  have hreg_delta (c : MonoidAlgebra ℂ G) : reg c (delta 1) = ∑ s ∈ c.coeff.support, c.coeff s • delta s :=
    lp.ext <| funext fun x => by
      rw [lp.coeFn_sum, Finset.sum_apply]
      simp [hreg, delta, Pi.single_apply, lp.coeFn_smul, inv_mul_eq_one, eq_comm]
  have hreg_delta_at (c : MonoidAlgebra ℂ G) (x : G) : reg c (delta 1) x = c.coeff x := by
    simp [hreg, delta, Pi.single_apply, inv_mul_eq_one, mul_ite, Finsupp.mem_support_iff, eq_comm]
  let p := 1 - b * a
  have hpp : IsIdempotentElem (reg p) := by
    rw [IsIdempotentElem, ← map_mul]; congr 1
    exact IsIdempotentElem.one_sub (by calc (b * a) * (b * a) = b * (a * b) * a := by simp [mul_assoc]
      _ = b * a := by rw [hab, mul_one])
  let M := (reg p).range
  let : M.HasOrthogonalProjection := ContinuousLinearMap.IsIdempotentElem.hasOrthogonalProjection_range hpp
  let E := M.starProjection
  have hEP (f : Hil G) : E (reg p f) = reg p f := Submodule.starProjection_eq_self_iff.2 ⟨f, rfl⟩
  have hPE (f : Hil G) : reg p (E f) = E f :=
    (LinearMap.IsIdempotentElem.mem_range_iff (ContinuousLinearMap.IsIdempotentElem.toLinearMap hpp)).1
      (M.starProjection_apply_mem f)
  have hR (g : G) (f : Hil G) : E (right g f) = right g (E f) := by
    have hright (v : Hil G) (x : G) : right g v x = v (x * g) := rfl
    have hcomm (v : Hil G) : reg p (right g v) = right g (reg p v) :=
      lp.ext <| funext fun x => by simp [hreg, hright, mul_assoc]
    have hm : M.map ((right g).toLinearEquiv : Hil G →ₗ[ℂ] Hil G) = M := by
      ext y; constructor
      · rintro ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨right g v, hcomm v⟩
      · rintro ⟨v, rfl⟩
        exact ⟨reg p ((right g).symm v), ⟨_, rfl⟩, by
          change right g (reg p ((right g).symm v)) = reg p v; rw [← hcomm, (right g).apply_symm_apply]⟩
    simpa only [E, hm, (right g).symm_apply_apply] using M.starProjection_map_apply (right g) (right g f)
  have htrace : reg p (E (delta 1)) 1 = E (reg p (delta 1)) 1 := by
    have hs (s : G) : E (delta s) 1 = E (delta 1) s⁻¹ := by
      rw [← hrdelta s, hR]; change E (delta 1) (1 * s⁻¹) = _; rw [one_mul]
    rw [hreg, hreg_delta, map_sum]
    simp only [map_smul, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hs, mul_one]
  have hp1 : p.coeff 1 = 0 := by
    have hc : (b * a).coeff 1 = (a * b).coeff 1 := by
      simp [MonoidAlgebra.coeff_mul_apply_left b a, MonoidAlgebra.coeff_mul_apply_right a b, mul_comm]
    simp [p, hc, hab]
  have he : E (delta 1) = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℂ)).1
    rw [M.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 (M.starProjection_apply_mem _)]
    have hid : inner ℂ (delta 1) (E (delta 1)) = E (delta 1) 1 := by
      simp [delta, lp.inner_single_left, RCLike.inner_apply]
    rw [hid, ← hPE (delta 1), htrace, hEP, hreg_delta_at, hp1]
  have hz : reg p (delta 1) = 0 := by
    rw [← hEP, hreg_delta, map_sum]
    exact Finset.sum_eq_zero fun s _ => by rw [map_smul, ← hrdelta s, hR, he, map_zero, smul_zero]
  suffices p = 0 from (sub_eq_zero.1 this).symm
  ext x; change p.coeff x = 0; rw [← hreg_delta_at, hz]; rfl

private theorem existsComplexPoint (R : Type*) [CommRing R] [Nontrivial R]
    [Algebra ℚ R] [Algebra.FiniteType ℚ R] : Nonempty (R →+* ℂ) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing ℚ (R ⧸ m)
  exact ⟨(IsAlgClosed.lift : (R ⧸ m) →ₐ[ℚ] ℂ).toRingHom.comp (Ideal.Quotient.mk m)⟩

theorem OMA.solution : type_of% @Kaplansky.direct_finiteness_conjecture.variants.char_zero := by
  classical
  intro K _ _ G _
  refine ⟨fun {a b} hab => ?_⟩
  ext g
  by_contra hn
  let c := (1 - b * a).coeff g
  have hne : c ≠ 0 := sub_ne_zero.2 (Ne.symm hn)
  let R := Algebra.adjoin ℚ (Set.range a.coeff ∪ Set.range b.coeff ∪ {c⁻¹})
  have : Algebra.FiniteType ℚ R :=
    Algebra.FiniteType.adjoin_of_finite ((a.coeff.finite_range.union b.coeff.finite_range).union (Set.finite_singleton _))
  have hlift (u : MonoidAlgebra K G) (hu : Set.range u.coeff ⊆ R) : ∃ x, mapRingHom G R.val.toRingHom x = u := by
    change u ∈ Set.range (MonoidAlgebra.map (M := G) R.val.toRingHom.toAddMonoidHom)
    rw [range_map]; exact fun i => ⟨⟨u.coeff i, hu ⟨i, rfl⟩⟩, rfl⟩
  obtain ⟨x, hx⟩ := hlift a fun _ h => Algebra.subset_adjoin (Or.inl (Or.inl h))
  obtain ⟨y, hy⟩ := hlift b fun _ h => Algebra.subset_adjoin (Or.inl (Or.inr h))
  let I := mapRingHom G R.val.toRingHom
  have hxy : x * y = 1 := MonoidAlgebra.map_injective (M := G) R.val.toRingHom.toAddMonoidHom Subtype.val_injective <| by
    change I (x * y) = I 1; simpa only [map_mul, map_one, I, hx, hy] using hab
  let r := (1 - y * x).coeff g
  have hr : (r : K) = c := by
    change R.val.toRingHom r = c
    rw [← coeff_mapRingHom R.val.toRingHom (1 - y * x) g]
    simp only [map_sub, map_one, map_mul, hx, hy, c]
  have hrt : r * (⟨c⁻¹, Algebra.subset_adjoin (Or.inr (Set.mem_singleton _))⟩ : R) = 1 :=
    Subtype.ext (by change (r : K) * c⁻¹ = 1; rw [hr, mul_inv_cancel₀ hne])
  obtain ⟨φ⟩ := existsComplexPoint R
  let J := mapRingHom G φ
  have hyx := complex_direct (J x) (J y) (by rw [← map_mul, hxy, map_one])
  have hJ : J (1 - y * x) = 0 := by rw [map_sub, map_one, map_mul, hyx, sub_self]
  have hz : φ r = 0 := by
    simpa only [J, coeff_mapRingHom, coeff_zero, Finsupp.zero_apply, r] using
      congrArg (fun z : MonoidAlgebra ℂ G => z.coeff g) hJ
  have := congrArg φ hrt
  simp [hz] at this
