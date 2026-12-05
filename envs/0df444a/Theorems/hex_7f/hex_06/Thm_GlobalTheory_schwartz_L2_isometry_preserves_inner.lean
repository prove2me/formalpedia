-- Prove2me | Theorems.hex_7f.hex_06.Thm_GlobalTheory_schwartz_L2_isometry_preserves_inner
-- name    : GlobalTheory.schwartz_L2_isometry_preserves_inner
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:46:15.384972+00:00
-- url     : https://prove2.me/theorems/7f06b716-3bc9-53b7-bc19-f041b2be98b6
-- title:
--   Global Theory: schwartz L2 isometry preserves inner
-- statement:
--   The Global Theory construction uses the schwartz L2 isometry preserves inner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SchwartzIsometryInnerProductEq.lean#L39-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SchwartzIsometryInnerProductEq.lean#L39-L46

import Mathlib
import Definitions.hex_0f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairInfApply
import Definitions.hex_21.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchwartzIsometryInnerProductEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory

theorem GlobalTheory.schwartz_L2_isometry_preserves_inner {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure] (T : SchwartzMap V ℂ →ₗ[ℂ] SchwartzMap V ℂ) :
    (∀ f, ∫ x, ‖T f x‖ ^ 2 ∂μ = ∫ x, ‖f x‖ ^ 2 ∂μ) →
    ∀ f g : SchwartzMap V ℂ, ∫ x, T f x * starRingEnd ℂ (T g x) ∂μ = ∫ x, f x * starRingEnd ℂ (g x) ∂μ := by sorry
