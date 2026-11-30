-- Prove2me | Theorems.hex_7c.hex_8e.Thm_GroundTheory_Automorphic_Sobolev_l2Norm_finset_sum_le
-- name    : GroundTheory.Automorphic.Sobolev.l2Norm_finset_sum_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:02:39.195807+00:00
-- url     : https://prove2.me/theorems/7c8edbcd-54dd-4d81-844f-0e9c24dbf118
-- title:
--   Sobolev: l2 Norm finset sum le
-- statement:
--   The Sobolev construction uses the l2 Norm finset sum le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCutoff.lean#L87-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCutoff.lean#L87-L95

import Mathlib
import Definitions.hex_5f.hex_f4.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoBasic
import Definitions.hex_77.hex_88.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCutoff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open MeasureTheory
open scoped ContDiff Nat
noncomputable section
variable {n : ℕ}

theorem GroundTheory.Automorphic.Sobolev.l2Norm_finset_sum_le {ι : Type*} (s : Finset ι) (F : ι → EuclideanSpace ℝ (Fin n) → ℝ)
    (hF : ∀ i ∈ s, MemLp (F i) 2 volume) : l2n (fun x ↦ ∑ i ∈ s, F i x) ≤ ∑ i ∈ s, l2n (F i) := by sorry
