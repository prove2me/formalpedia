-- Prove2me | Theorems.hex_b7.hex_ae.Thm_GlobalTheory_T_schwartz_tendsto_operatorCurve_of_pointwise
-- name    : GlobalTheory.T.schwartz_tendsto_operatorCurve_of_pointwise
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T15:03:09.5704+00:00
-- url     : https://prove2.me/theorems/b7aec637-42c4-519d-a4a9-792becb44125
-- title:
--   T: schwartz tendsto operator Curve of pointwise
-- statement:
--   The T construction uses the schwartz tendsto operator Curve of pointwise property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SchwartzTendstoOperatorCurveOfPointwiseStatement.lean#L6-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SchwartzTendstoOperatorCurveOfPointwiseStatement.lean#L6-L11

import Mathlib
import Definitions.hex_c7.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchwartzTendstoOperatorCurveOfPointwise
import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzMapBarrelledSpace
import Definitions.hex_41.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchwartzTendstoOperatorCurveOfPointwiseStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.schwartz_tendsto_operatorCurve_of_pointwise : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (S : ℝ → SchwartzMap V ℂ →L[ℂ] SchwartzMap V ℂ),
    (∀ f, Filter.Tendsto (fun t => S t f) (nhdsWithin 0 {0}ᶜ) (nhds f)) →
    ∀ (g : ℝ → SchwartzMap V ℂ) (g₀ : SchwartzMap V ℂ), Filter.Tendsto g (nhdsWithin 0 {0}ᶜ) (nhds g₀) →
      Filter.Tendsto (fun t => S t (g t)) (nhdsWithin 0 {0}ᶜ) (nhds g₀) := by sorry
