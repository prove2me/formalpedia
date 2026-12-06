-- Prove2me | Theorems.hex_99.hex_9f.Thm_Kyprianou_Ch09_B1_sourceRussianGameLowStoppedValuesV1
-- name    : Kyprianou.Ch09.B1.sourceRussianGameLowStoppedValuesV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T05:52:37.783791+00:00
-- url     : https://prove2.me/theorems/999f5f66-86fa-54bd-9ecf-58e66a45f6c6
-- title:
--   Stopped expectations for the low-penalty Russian game
-- statement:
--   Combine the real tail kernel and the correction estimate at the first stop.
-- source:
--   Kyprianou (2006), Chapter 9.

import Definitions.hex_78.hex_2c.Def_Kyprianou_Ch09_SourceReflected
import Mathlib.Probability.Distributions.Exponential
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Topology
open Kyprianou.Ch09.B1

/-- Original-P low-penalty candidate inequalities before the holder threshold
or before a frozen-maximum writer threshold. All times in the source
Wiener-Hopf and Esscher identities are sampled from the original process. -/

theorem Kyprianou.Ch09.B1.sourceRussianGameLowStoppedValuesV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (ψ : ℝ → ℝ) (d : ℝ) (S : ℝ≥0 → Ω → ℝ)
    (J : Measure ℝ) (q x z φ c : ℝ) (W : ℝ → ℝ)
    (hX : SourceModel P X F) (hBV : IsBVNegativeLevy P X ψ d S J)
    (hq : 0 < q) (hx : 0 ≤ x) (hφ : 1 < φ) (hc : 0 ≤ c) (hW : IsScale ψ q W)
    (H : (ℝ × (ℝ≥0 → ℝ)) × ℝ → ℝ≥0∞) (hHm : Measurable H)
    (hH : ∀ (f : ℝ≥0 → ℝ), f 0 = 0 →
      (∀ t, ContinuousWithinAt f (Ici t) t) →
      (∀ t, BddAbove (f '' Icc 0 t)) →
      ∀ (a t : ℝ),
        let u := Real.toNNReal t
        let M := max a (sSup (f '' Icc 0 u))
        H ((a,f),t) = if z < M - f u then ENNReal.ofReal (Real.exp M) else 0)
    (hτs : AdmissibleFiniteStop P F (firstStrictReflectedAbove X x z)) :
    let v := fun a => Real.exp a * scaleZ q W (z-a)
    let u := fun a => v a + Real.exp ((1-φ)*a)*c
    (∀ a ≥ 0, (∫⁻ f, ∫⁻ t, H ((a,f),t) ∂expMeasure q ∂(P.map (fun w s => X s w))) =
      ENNReal.ofReal (u a)) →
    ∀ τ, AdmissibleFiniteStop P F τ →
      let T := fun w => (τ w).untopD (0 : ℝ≥0)
      let M := fun w => max x (pathSupAt X (↑(T w) : WithTop ℝ≥0) w)
      let C := fun w => Real.exp (-q * (T w : ℝ) + X (T w) w) * v (M w - X (T w) w)
      let B := fun w => Real.exp (φ * X (T w) w - q * (T w : ℝ))
      Integrable B P → (∫ w, B w ∂P) = 1 →
      Integrable C P ∧
      ((∀ᵐ w ∂P, τ w ≤ firstStrictReflectedAbove X x z w) → v x ≤ ∫ w, C w ∂P) ∧
      ((M =ᵐ[P] (fun _ => x)) → (∫ w, C w ∂P) ≤ v x) := by sorry
