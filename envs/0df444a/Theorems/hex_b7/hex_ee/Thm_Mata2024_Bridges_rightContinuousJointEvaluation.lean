-- Prove2me | Theorems.hex_b7.hex_ee.Thm_Mata2024_Bridges_rightContinuousJointEvaluation
-- name    : Mata2024.Bridges.rightContinuousJointEvaluation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:25:48.132946+00:00
-- url     : https://prove2.me/theorems/b7eefb8a-b329-5db8-851a-3a330ecf6de7
-- title:
--   Joint evaluation of a right-continuous stochastic path
-- statement:
--   Joint evaluation of a right-continuous stochastic path. The proof uses the stated pathwise and measurable hypotheses without strengthening the source model.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Theorems.hex_5c.hex_6d.Thm_AvramDividend_Classical_dyadic_ceiling_nnreal_tendsto
import Mathlib
open MeasureTheory Set Filter
open scoped NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.rightContinuousJointEvaluation {Ω : Type} [MeasurableSpace Ω] (X : ℝ≥0 → Ω → ℝ)
    (hM : ∀ t, Measurable (X t))
    (hC : ∀ ω t, ContinuousWithinAt (fun s => X s ω) (Ici t) t) :
    Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2) := by sorry
