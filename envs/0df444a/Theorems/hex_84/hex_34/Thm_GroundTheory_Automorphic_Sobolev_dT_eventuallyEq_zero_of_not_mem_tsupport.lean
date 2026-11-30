-- Prove2me | Theorems.hex_84.hex_34.Thm_GroundTheory_Automorphic_Sobolev_dT_eventuallyEq_zero_of_not_mem_tsupport
-- name    : GroundTheory.Automorphic.Sobolev.dT_eventuallyEq_zero_of_not_mem_tsupport
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:28:47.056079+00:00
-- url     : https://prove2.me/theorems/8434cd5c-c1f4-5d65-a010-70a7b041b45e
-- title:
--   Sobolev: d T eventually Eq zero of not mem tsupport
-- statement:
--   The Sobolev construction uses the d T eventually Eq zero of not mem tsupport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoStep.lean#L376-L381
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoStep.lean#L376-L381

import Mathlib
import Definitions.hex_b2.hex_0d.Def_GroundTheory_AutomorphicForms_PartialDifferential_SqrtSumPdTMulSubLe
import Definitions.hex_42.hex_24.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open MeasureTheory Finset
open scoped ContDiff
noncomputable section
variable {n : ℕ}

theorem GroundTheory.Automorphic.Sobolev.dT_eventuallyEq_zero_of_not_mem_tsupport {f : EuclideanSpace ℝ (Fin n) → ℂ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ tsupport f) {k : ℕ}
    (v : Fin k → EuclideanSpace ℝ (Fin n)) : dT v f =ᶠ[nhds x] fun _ ↦ 0 := by sorry
