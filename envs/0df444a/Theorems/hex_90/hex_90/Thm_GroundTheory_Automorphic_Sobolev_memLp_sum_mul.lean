-- Prove2me | Theorems.hex_90.hex_90.Thm_GroundTheory_Automorphic_Sobolev_memLp_sum_mul
-- name    : GroundTheory.Automorphic.Sobolev.memLp_sum_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:29:02.12771+00:00
-- url     : https://prove2.me/theorems/909043ee-635c-4625-aa75-196a85c3e35b
-- title:
--   Sobolev: mem Lp sum mul
-- statement:
--   The Sobolev construction uses the mem Lp sum mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoStep.lean#L397-L400
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoStep.lean#L397-L400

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

theorem GroundTheory.Automorphic.Sobolev.memLp_sum_mul {ι : Type*} (T : Finset ι) (c : ι → ℝ)
    (G : ι → EuclideanSpace ℝ (Fin n) → ℝ) (hG : ∀ t ∈ T, MemLp (G t) 2 volume) :
    MemLp (fun x ↦ ∑ t ∈ T, c t * G t x) 2 volume := by sorry
