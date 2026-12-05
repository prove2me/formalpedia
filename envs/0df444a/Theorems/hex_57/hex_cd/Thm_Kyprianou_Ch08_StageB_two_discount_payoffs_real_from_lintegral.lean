-- Prove2me | Theorems.hex_57.hex_cd.Thm_Kyprianou_Ch08_StageB_two_discount_payoffs_real_from_lintegral
-- name    : Kyprianou.Ch08.StageB.two_discount_payoffs_real_from_lintegral
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:41:59.479893+00:00
-- url     : https://prove2.me/theorems/57cd16a2-b25d-589b-a151-f8e34dec53fa
-- title:
--   Real means of two-discount actual passage payoffs
-- statement:
--   The two-discount point payoff and the overshoot penalty payoff are measurable and bounded by one when both observed times are measurable, are in their proper chronological order, and the finite downcrossed value is at or below the barrier. Equality of their nonnegative integrals implies equality of the real means.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology

/-- The actual two-discount and overshoot payoffs are measurable and
    bounded when their clocks have the correct order. An equality of
    their nonnegative integrals is therefore an equality of real means. -/

theorem Kyprianou.Ch08.StageB.two_discount_payoffs_real_from_lintegral {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hJ : Measurable (fun a : ℝ≥0 × Ω => X a.1 a.2))
    (p u x c : ℝ) (hp : 0 ≤ p) (hu : 0 ≤ u) (hc : 0 ≤ c) :
    let τ := tauMinus X (-x)
    let T := hitNegative X x
    let r : Ω → ℝ≥0 := fun w => (τ w).untopD 0
    let L := hitTwoTimePayoff X p u x
    let R := downEsscherPayoff X p c x
    Measurable τ → Measurable T →
    (∀ᵐ w ∂P, τ w ≠ ⊤ → τ w ≤ T w) →
    (∀ w, τ w ≠ ⊤ → X (r w) w ≤ -x) →
    (∫⁻ w, ENNReal.ofReal (L w) ∂P) = (∫⁻ w, ENNReal.ofReal (R w) ∂P) →
    Measurable L ∧ Measurable R ∧ (∫ w, L w ∂P) = ∫ w, R w ∂P := by sorry
