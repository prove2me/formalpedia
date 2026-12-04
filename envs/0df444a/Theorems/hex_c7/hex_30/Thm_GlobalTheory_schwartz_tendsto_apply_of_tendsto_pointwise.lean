-- Prove2me | Theorems.hex_c7.hex_30.Thm_GlobalTheory_schwartz_tendsto_apply_of_tendsto_pointwise
-- name    : GlobalTheory.schwartz_tendsto_apply_of_tendsto_pointwise
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:48:14.042201+00:00
-- url     : https://prove2.me/theorems/c730175e-c06c-5628-a675-065ad661f43d
-- title:
--   Global Theory: schwartz tendsto apply of tendsto pointwise
-- statement:
--   The Global Theory construction uses the schwartz tendsto apply of tendsto pointwise property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SchwartzTendstoOperatorCurveOfPointwise.lean#L9-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SchwartzTendstoOperatorCurveOfPointwise.lean#L9-L30

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzMapBarrelledSpace
import Definitions.hex_c7.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchwartzTendstoOperatorCurveOfPointwise
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open scoped Uniformity
open GlobalTheory

theorem GlobalTheory.schwartz_tendsto_apply_of_tendsto_pointwise :
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (S : ℝ → SchwartzMap V ℂ →L[ℂ] SchwartzMap V ℂ),
    (∀ f, Filter.Tendsto (fun t => S t f) (nhdsWithin 0 {0}ᶜ) (nhds f)) →
    ∀ (g : ℝ → SchwartzMap V ℂ) (g₀ : SchwartzMap V ℂ), Filter.Tendsto g (nhdsWithin 0 {0}ᶜ) (nhds g₀) →
      Filter.Tendsto (fun t => S t (g t)) (nhdsWithin 0 {0}ᶜ) (nhds g₀) := by sorry
