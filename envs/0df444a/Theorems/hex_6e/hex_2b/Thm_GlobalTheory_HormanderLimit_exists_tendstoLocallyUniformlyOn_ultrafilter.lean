-- Prove2me | Theorems.hex_6e.hex_2b.Thm_GlobalTheory_HormanderLimit_exists_tendstoLocallyUniformlyOn_ultrafilter
-- name    : GlobalTheory.HormanderLimit.exists_tendstoLocallyUniformlyOn_ultrafilter
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:03:34.362292+00:00
-- url     : https://prove2.me/theorems/6e2b9110-cbac-52d4-8835-7e9164811ce7
-- title:
--   Hormander Limit: exists tendsto Locally Uniformly On ultrafilter
-- statement:
--   The Hormander Limit construction uses the exists tendsto Locally Uniformly On ultrafilter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PlurisubharmonicDecreasingLimitExtension.lean#L11-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PlurisubharmonicDecreasingLimitExtension.lean#L11-L57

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

theorem GlobalTheory.HormanderLimit.exists_tendstoLocallyUniformlyOn_ultrafilter {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {U : Set E} {F : ℕ → E → ℂ} (hF : ∀ k, DifferentiableOn ℂ (F k) U)
    (hb : ∀ c ∈ U, ∃ r > 0, ∃ M : ℝ, ball c r ⊆ U ∧ ∀ k, ∀ z ∈ ball c r, ‖F k z‖ ≤ M)
    (𝒰 : Ultrafilter ℕ) : ∃ f : E → ℂ, TendstoLocallyUniformlyOn F f (𝒰 : Filter ℕ) U := by sorry
