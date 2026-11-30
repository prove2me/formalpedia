-- Prove2me | Theorems.hex_6a.hex_ea.Thm_GlobalTheory_HormanderLimit_locally_bounded_of_lintegral
-- name    : GlobalTheory.HormanderLimit.locally_bounded_of_lintegral
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:03:36.913429+00:00
-- url     : https://prove2.me/theorems/6aea6242-b18d-5b63-91b0-e2729c3c1ab4
-- title:
--   Hormander Limit: locally bounded of lintegral
-- statement:
--   The Hormander Limit construction uses the locally bounded of lintegral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PlurisubharmonicDecreasingLimitExtension.lean#L74-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PlurisubharmonicDecreasingLimitExtension.lean#L74-L100

import Mathlib
import Definitions.hex_4b.hex_dc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfC
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_5b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EnormPowLeInvMeasureMulLintegralBall
import Definitions.hex_c9.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlurisubharmonicDecreasingLimitExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.L2DbarEstimates MeasureTheory Metric Set Filter
open scoped ENNReal ContDiff Topology
open GlobalTheory GlobalTheory.HormanderLimit

theorem GlobalTheory.HormanderLimit.locally_bounded_of_lintegral {n : ℕ} {U : Set (V n)} (hU : IsOpen U) {F : ℕ → V n → ℂ}
    (hF : ∀ k, DifferentiableOn ℂ (F k) U)
    (hb : ∀ K ⊆ U, IsCompact K → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ k, ∫⁻ z in K, ‖F k z‖ₑ ^ 2 ≤ C) :
    ∀ c ∈ U, ∃ r > 0, ∃ M : ℝ, ball c r ⊆ U ∧ ∀ k, ∀ z ∈ ball c r, ‖F k z‖ ≤ M := by sorry
