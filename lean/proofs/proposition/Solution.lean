import Target
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Topology.ContinuousMap.ContinuousSqrt
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.ContinuousMap.Units
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

open Polynomial Set
open scoped ComplexOrder

private abbrev parameterSet : Set ℝ := Icc (2 / 5) (5 / 6)
private abbrev Parameter := ↥parameterSet
private abbrev SendovAlgebra := C(Parameter, ℂ)

private theorem exists_small_outside (s : Set ℝ) (hs : s.Finite) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, c ∉ s ∧ |c| < δ := by
  by_contra! h
  exact (Set.Ioo_infinite (neg_lt_self hδ)).not_finite
    (hs.subset fun x hx => by
      by_contra hx'
      exact (not_le_of_gt (abs_lt.mpr hx)) (h x hx'))

private theorem dense_units_sendov : Dense {f : SendovAlgebra | IsUnit f} := by
  intro f
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let δ := ε / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let realPart : C(Parameter, ℝ) := ⟨fun x => (f x).re, by fun_prop⟩
  have hmem : realPart ∈ closure (polynomialFunctions parameterSet : Set C(Parameter, ℝ)) := by
    change realPart ∈ (polynomialFunctions parameterSet).topologicalClosure
    rw [polynomialFunctions.topologicalClosure]
    trivial
  obtain ⟨g, hg, hdist⟩ := Metric.mem_closure_iff.mp hmem δ hδ
  rw [polynomialFunctions_coe] at hg
  obtain ⟨p, rfl⟩ := hg
  obtain ⟨r, hr, hrδ⟩ := exists_small_outside {-(p.eval 0)} (finite_singleton _) hδ
  let q := p + C r
  have hq : q ≠ 0 := by
    intro he
    have he' := congrArg (fun p : ℝ[X] => p.eval 0) he
    simp [q] at he'
    exact hr (Set.mem_singleton_iff.mpr (by linarith))
  let bad : Set ℝ := (fun x : Parameter => -(f x).im) ''
    ((fun x : Parameter => (x : ℝ)) ⁻¹' {y | q.IsRoot y})
  have hbad : bad.Finite :=
    ((finite_setOfPred_isRoot hq).preimage Subtype.val_injective.injOn).image _
  obtain ⟨c, hc, hcδ⟩ := exists_small_outside bad hbad hδ
  let F : SendovAlgebra := ⟨fun x => ⟨q.eval (x : ℝ), (f x).im + c⟩, by
    change Continuous (fun x : Parameter => Complex.equivRealProdCLM.symm (q.eval (x : ℝ), (f x).im + c))
    exact Complex.equivRealProdCLM.symm.continuous.comp
      ((q.toContinuousMapOn parameterSet).continuous.prodMk (by fun_prop))⟩
  refine ⟨F, (ContinuousMap.isUnit_iff_forall_ne_zero F).mpr (fun x hz => hc ?_), ?_⟩
  · have hre := congrArg Complex.re hz
    have him := congrArg Complex.im hz
    change q.eval (x : ℝ) = (0 : ℂ).re at hre
    change (f x).im + c = (0 : ℂ).im at him
    refine ⟨x, ?_, ?_⟩
    · simpa using hre
    · simp at him
      linarith
  · refine lt_of_le_of_lt ((ContinuousMap.dist_le (le_of_lt (show 0 < 3 * δ by positivity))).2
      fun x => ?_) (show 3 * δ < ε by dsimp [δ]; linarith)
    have hpoint := (ContinuousMap.dist_le hδ.le).mp hdist.le x
    change dist (f x).re (p.eval (x : ℝ)) ≤ δ at hpoint
    rw [Real.dist_eq] at hpoint
    rw [dist_eq_norm]
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    simp only [Complex.sub_re, Complex.sub_im]
    change |(f x).re - q.eval (x : ℝ)| + |(f x).im - ((f x).im + c)| ≤ 3 * δ
    have hreal : (f x).re - q.eval (x : ℝ) = ((f x).re - p.eval (x : ℝ)) + (-r) := by
      simp [q]
      ring
    have himag : (f x).im - ((f x).im + c) = -c := by ring
    rw [hreal, himag, abs_neg]
    have habs := abs_add_le ((f x).re - p.eval (x : ℝ)) (-r)
    rw [abs_neg] at habs
    linarith

private noncomputable def plusRoot (t : Parameter) : ℝ := t
private noncomputable def minusRoot (t : Parameter) : ℝ := -(1 / (3 * (t : ℝ)))
private noncomputable def movingRoot (t : Parameter) : ℝ :=
  3 / 2 * (plusRoot t + minusRoot t)

private theorem parameter_pos (t : Parameter) : 0 < (t : ℝ) :=
  lt_of_lt_of_le (by norm_num) t.property.1

private theorem plus_bounds (t : Parameter) :
    (2 : ℝ) / 5 ≤ plusRoot t ∧ plusRoot t ≤ 5 / 6 := t.property

private theorem minus_bounds (t : Parameter) :
    -(5 : ℝ) / 6 ≤ minusRoot t ∧ minusRoot t ≤ -(2 / 5) := by
  have ht := parameter_pos t
  have hden : 0 < 3 * (t : ℝ) := by positivity
  have hlo := t.property.1
  have hhi := t.property.2
  unfold minusRoot
  constructor
  · rw [le_neg, div_le_iff₀ hden]
    linarith
  · rw [neg_le, le_div_iff₀ hden]
    linarith

private theorem moving_bounds (t : Parameter) :
    -(13 : ℝ) / 20 ≤ movingRoot t ∧ movingRoot t ≤ 13 / 20 := by
  obtain ⟨hp, hp'⟩ := plus_bounds t
  obtain ⟨hm, hm'⟩ := minus_bounds t
  unfold movingRoot
  constructor <;> linarith

private theorem continuous_minusRoot : Continuous minusRoot := by
  unfold minusRoot
  exact (continuous_const.div
    (continuous_const.mul continuous_subtype_val)
    (fun t => mul_ne_zero (by norm_num) (parameter_pos t).ne')).neg

private theorem continuous_movingRoot : Continuous movingRoot := by
  unfold movingRoot plusRoot
  exact continuous_const.mul (continuous_subtype_val.add continuous_minusRoot)

private noncomputable def complexify (f : Parameter → ℝ) (hf : Continuous f) :
    SendovAlgebra :=
  ⟨fun t => (f t : ℂ), Complex.continuous_ofReal.comp hf⟩

private noncomputable def aRoots : Fin 3 → SendovAlgebra :=
  ![complexify movingRoot continuous_movingRoot, -1, 1]

private noncomputable def bRoots : Fin 2 → SendovAlgebra :=
  ![complexify plusRoot continuous_subtype_val, complexify minusRoot continuous_minusRoot]

private theorem disc_iff_pointwise (a z : SendovAlgebra) :
    sendovUnitDisc a z ↔ ∀ t, ‖z t - a t‖ ≤ 1 := by
  rw [sendovUnitDisc, ContinuousMap.le_def]
  refine forall_congr' fun t => ?_
  change (z t - a t) * star (z t - a t) ≤ (1 : ℂ) ↔ _
  rw [show star (z t - a t) = (starRingEnd ℂ) (z t - a t) from rfl,
    Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_one, Complex.real_le_real]
  constructor
  · intro h
    nlinarith [norm_nonneg (z t - a t)]
  · intro h
    nlinarith [norm_nonneg (z t - a t)]

private theorem aRoots_in_disc : ∀ j, sendovUnitDisc 0 (aRoots j) := by
  intro j
  rw [disc_iff_pointwise]
  intro t
  fin_cases j
  · change ‖(movingRoot t : ℂ) - 0‖ ≤ 1
    rw [sub_zero, Complex.norm_real, Real.norm_eq_abs, abs_le]
    obtain ⟨hl, hu⟩ := moving_bounds t
    constructor <;> linarith
  · change ‖(-1 : ℂ) - 0‖ ≤ 1
    simp
  · change ‖(1 : ℂ) - 0‖ ≤ 1
    simp

private theorem bRoots_in_disc : ∀ k : Fin (3 - 1), sendovUnitDisc 0 (bRoots k) := by
  intro k
  rw [disc_iff_pointwise]
  intro t
  change Fin 2 at k
  fin_cases k
  · change ‖(plusRoot t : ℂ) - 0‖ ≤ 1
    rw [sub_zero, Complex.norm_real, Real.norm_eq_abs, abs_le]
    obtain ⟨hl, hu⟩ := plus_bounds t
    constructor <;> linarith
  · change ‖(minusRoot t : ℂ) - 0‖ ≤ 1
    rw [sub_zero, Complex.norm_real, Real.norm_eq_abs, abs_le]
    obtain ⟨hl, hu⟩ := minus_bounds t
    constructor <;> linarith

private theorem convex_weights (v : Parameter → ℝ) (hv : Continuous v)
    (hbound : ∀ t, -(5 : ℝ) / 6 ≤ v t ∧ v t ≤ 5 / 6) :
    ∃ w : Fin 3 → SendovAlgebra, (∀ j, 0 ≤ w j) ∧
      (∑ j, w j) = 1 ∧ (∑ j, w j * aRoots j) = complexify v hv := by
  let d : Parameter → ℝ := fun t => v t - movingRoot t / 20
  have hd : Continuous d := hv.sub (continuous_movingRoot.div_const 20)
  let w₀ := complexify (fun _ => 1 / 20) continuous_const
  let w₁ := complexify (fun t => (19 / 20 - d t) / 2)
    ((continuous_const.sub hd).div_const 2)
  let w₂ := complexify (fun t => (19 / 20 + d t) / 2)
    ((continuous_const.add hd).div_const 2)
  refine ⟨![w₀, w₁, w₂], ?_, ?_, ?_⟩
  · intro j
    rw [ContinuousMap.le_def]
    intro t
    obtain ⟨hlo, hhi⟩ := hbound t
    obtain ⟨ha, ha'⟩ := moving_bounds t
    fin_cases j
    · change (0 : ℂ) ≤ ((1 / 20 : ℝ) : ℂ)
      exact Complex.zero_le_real.mpr (by norm_num)
    · change (0 : ℂ) ≤ (((19 / 20 - d t) / 2 : ℝ) : ℂ)
      apply Complex.zero_le_real.mpr
      dsimp [d]
      linarith
    · change (0 : ℂ) ≤ (((19 / 20 + d t) / 2 : ℝ) : ℂ)
      apply Complex.zero_le_real.mpr
      dsimp [d]
      linarith
  · rw [Fin.sum_univ_three]
    apply ContinuousMap.ext
    intro t
    change ((1 / 20 : ℝ) : ℂ) + (((19 / 20 - d t) / 2 : ℝ) : ℂ) +
      (((19 / 20 + d t) / 2 : ℝ) : ℂ) = 1
    exact_mod_cast (show (1 / 20 : ℝ) + (19 / 20 - d t) / 2 +
      (19 / 20 + d t) / 2 = 1 by ring)
  · rw [Fin.sum_univ_three]
    apply ContinuousMap.ext
    intro t
    change ((1 / 20 : ℝ) : ℂ) * (movingRoot t : ℂ) +
      (((19 / 20 - d t) / 2 : ℝ) : ℂ) * (-1) +
      (((19 / 20 + d t) / 2 : ℝ) : ℂ) * 1 = (v t : ℂ)
    exact_mod_cast (show (1 / 20 : ℝ) * movingRoot t +
      (19 / 20 - d t) / 2 * (-1) + (19 / 20 + d t) / 2 * 1 = v t by
        dsimp [d]
        ring)

private theorem bRoots_have_weights : ∀ k : Fin (3 - 1), ∃ w : Fin 3 → SendovAlgebra,
    (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧ (∑ j, w j * aRoots j) = bRoots k := by
  intro k
  change Fin 2 at k
  fin_cases k
  · exact convex_weights plusRoot continuous_subtype_val fun t =>
      ⟨(by linarith [(plus_bounds t).1]), (plus_bounds t).2⟩
  · exact convex_weights minusRoot continuous_minusRoot fun t =>
      ⟨(minus_bounds t).1, (by linarith [(minus_bounds t).2])⟩

private theorem cubic_derivative {R : Type} [CommRing R] (x u v : R)
    (hs : 2 * x = 3 * (u + v)) (hp : 3 * (u * v) = -1) :
    ((X - C x) * (X - C (-1)) * (X - C 1)).derivative =
      C 3 * ((X - C u) * (X - C v)) := by
  have hs' := congrArg (C : R →+* R[X]) hs
  have hp' := congrArg (C : R →+* R[X]) hp
  simp only [map_mul, map_add, map_ofNat, map_neg, map_one] at hs' hp' ⊢
  simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, derivative_neg,
    derivative_one, neg_zero, sub_zero, one_mul, mul_one]
  linear_combination -X * hs' - hp'

private theorem factors :
    (sendovPolynomial aRoots).derivative = C (3 : SendovAlgebra) * sendovPolynomial bRoots := by
  rw [sendovPolynomial, sendovPolynomial, Fin.prod_univ_three, Fin.prod_univ_two]
  change ((X - C (complexify movingRoot continuous_movingRoot)) * (X - C (-1)) *
    (X - C 1)).derivative =
      C 3 * ((X - C (complexify plusRoot continuous_subtype_val)) *
        (X - C (complexify minusRoot continuous_minusRoot)))
  apply cubic_derivative
  · apply ContinuousMap.ext
    intro t
    change 2 * (movingRoot t : ℂ) = 3 * ((plusRoot t : ℂ) + (minusRoot t : ℂ))
    exact_mod_cast (show 2 * movingRoot t = 3 * (plusRoot t + minusRoot t) by
      unfold movingRoot
      ring)
  · apply ContinuousMap.ext
    intro t
    change 3 * ((plusRoot t : ℂ) * (minusRoot t : ℂ)) = -1
    exact_mod_cast (show 3 * (plusRoot t * minusRoot t) = -1 by
      unfold plusRoot minusRoot
      field_simp [(parameter_pos t).ne'])

private noncomputable def leftEndpoint : Parameter := ⟨2 / 5, by constructor <;> norm_num⟩
private noncomputable def rightEndpoint : Parameter := ⟨5 / 6, by constructor <;> norm_num⟩

private theorem critical_values (z : SendovAlgebra)
    (hz : (sendovPolynomial aRoots).derivative.eval z = 0) (t : Parameter) :
    z t = (plusRoot t : ℂ) ∨ z t = (minusRoot t : ℂ) := by
  rw [factors, sendovPolynomial, Fin.prod_univ_two] at hz
  simp only [eval_mul, eval_sub, eval_X, eval_C] at hz
  have ht := congrArg (fun f : SendovAlgebra => f t) hz
  change (3 : ℂ) * ((z t - (plusRoot t : ℂ)) * (z t - (minusRoot t : ℂ))) = 0 at ht
  rcases mul_eq_zero.mp ht with h | h
  · norm_num at h
  · simpa only [mul_eq_zero, sub_eq_zero] using h

private theorem no_nearby_critical_root (z : SendovAlgebra)
    (hz : (sendovPolynomial aRoots).derivative.eval z = 0)
    (hclose : sendovUnitDisc (aRoots 0) z) : False := by
  have hd := (disc_iff_pointwise _ _).mp hclose
  have hleft : (z leftEndpoint).re < 0 := by
    rcases critical_values z hz leftEndpoint with h | h
    · have hh := hd leftEndpoint
      rw [h] at hh
      change ‖(plusRoot leftEndpoint : ℂ) - (movingRoot leftEndpoint : ℂ)‖ ≤ 1 at hh
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hh
      norm_num [plusRoot, minusRoot, movingRoot, leftEndpoint] at hh
    · rw [h, Complex.ofReal_re]
      linarith [(minus_bounds leftEndpoint).2]
  have hright : 0 < (z rightEndpoint).re := by
    rcases critical_values z hz rightEndpoint with h | h
    · rw [h, Complex.ofReal_re]
      linarith [(plus_bounds rightEndpoint).1]
    · have hh := hd rightEndpoint
      rw [h] at hh
      change ‖(minusRoot rightEndpoint : ℂ) - (movingRoot rightEndpoint : ℂ)‖ ≤ 1 at hh
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hh
      norm_num [plusRoot, minusRoot, movingRoot, rightEndpoint] at hh
  have : PreconnectedSpace Parameter :=
    Subtype.preconnectedSpace (isPreconnected_Icc : IsPreconnected parameterSet)
  obtain ⟨t, ht⟩ := intermediate_value_univ leftEndpoint rightEndpoint
    (Complex.continuous_re.comp z.continuous) (show 0 ∈ Icc (z leftEndpoint).re
      (z rightEndpoint).re from ⟨hleft.le, hright.le⟩)
  change (z t).re = 0 at ht
  rcases critical_values z hz t with h | h
  · rw [h, Complex.ofReal_re] at ht
    linarith [(plus_bounds t).1]
  · rw [h, Complex.ofReal_re] at ht
    linarith [(minus_bounds t).2]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  obtain ⟨z, hz, hdisc⟩ := h SendovAlgebra dense_units_sendov 3 (by decide) aRoots
    aRoots_in_disc bRoots factors bRoots_in_disc bRoots_have_weights 0
  exact no_nearby_critical_root z hz hdisc
