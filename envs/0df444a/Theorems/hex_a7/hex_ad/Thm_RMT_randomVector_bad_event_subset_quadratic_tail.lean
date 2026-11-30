-- Prove2me | Theorems.hex_a7.hex_ad.Thm_RMT_randomVector_bad_event_subset_quadratic_tail
-- name    : RMT.randomVector_bad_event_subset_quadratic_tail
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:32:45.615953+00:00
-- url     : https://prove2.me/theorems/a7ad01de-b0bb-5aa2-9555-79bc30377c59
-- title:
--   RMT: random Vector bad event subset quadratic tail
-- statement:
--   The RMT construction uses the random Vector bad event subset quadratic tail property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L2744-L2775
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L2744-L2775

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]

theorem RMT.randomVector_bad_event_subset_quadratic_tail {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {X : Fin n → Ω → ℝ}
    (hX_sq_int : ∀ i, Integrable (fun ω => X i ω ^ 2) μ)
    (hsecond : ∀ i, ∫ ω, X i ω ^ 2 ∂μ = 1) {t : ℝ}
    (ht_nonneg : 0 ≤ t) (ht_le : t ≤ √(n : ℝ)) :
    {ω | ‖HansonWright.randomVector X ω‖ < √(n : ℝ) - t} ⊆
      {ω | √(n : ℝ) * t ≤
        |HansonWright.centeredQuadraticForm μ (1 : Matrix (Fin n) (Fin n) ℝ) X ω|} := by sorry
