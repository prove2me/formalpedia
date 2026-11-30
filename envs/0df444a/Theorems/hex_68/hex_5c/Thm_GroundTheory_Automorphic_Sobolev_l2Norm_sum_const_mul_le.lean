-- Prove2me | Theorems.hex_68.hex_5c.Thm_GroundTheory_Automorphic_Sobolev_l2Norm_sum_const_mul_le
-- name    : GroundTheory.Automorphic.Sobolev.l2Norm_sum_const_mul_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:29:24.449207+00:00
-- url     : https://prove2.me/theorems/685cfdc4-595b-49da-aa53-91ec3a1a48f5
-- title:
--   Sobolev: l2 Norm sum const mul le
-- statement:
--   The Sobolev construction uses the l2 Norm sum const mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoStep.lean#L390-L395
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoStep.lean#L390-L395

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

theorem GroundTheory.Automorphic.Sobolev.l2Norm_sum_const_mul_le {ι : Type*} (T : Finset ι) (c : ι → ℝ) (hc : ∀ t ∈ T, 0 ≤ c t)
    (G : ι → EuclideanSpace ℝ (Fin n) → ℝ) (hG : ∀ t ∈ T, MemLp (G t) 2 volume) :
    l2n (fun x ↦ ∑ t ∈ T, c t * G t x) ≤ ∑ t ∈ T, c t * l2n (G t) := by sorry
