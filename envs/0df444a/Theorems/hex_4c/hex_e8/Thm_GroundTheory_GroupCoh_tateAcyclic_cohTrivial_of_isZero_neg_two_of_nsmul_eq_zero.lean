-- Prove2me | Theorems.hex_4c.hex_e8.Thm_GroundTheory_GroupCoh_tateAcyclic_cohTrivial_of_isZero_neg_two_of_nsmul_eq_zero
-- name    : GroundTheory.GroupCoh.tateAcyclic_cohTrivial_of_isZero_neg_two_of_nsmul_eq_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T03:16:26.40664+00:00
-- url     : https://prove2.me/theorems/4ce89ea6-ab04-4934-84a3-b98827400d61
-- title:
--   Group Coh: tate Acyclic coh Trivial of is Zero neg two of nsmul eq zero
-- statement:
--   The Group Coh construction uses the tate Acyclic coh Trivial of is Zero neg two of nsmul eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/TateCohomology/PGroupCohTrivialInt.lean#L121-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/TateCohomology/PGroupCohTrivialInt.lean#L121-L138

import Mathlib
import Definitions.hex_64.hex_aa.Def_GroundTheory_TateCohomology_PGroupCohTrivial
import Definitions.hex_75.hex_66.Def_GroundTheory_TateCohomology_TateAddEquivAbelianizationTateClass
import Definitions.hex_4e.hex_24.Def_GroundTheory_TateCohomology_PGroupCohTrivialInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.GroupCoh
open CategoryTheory Limits Rep groupHomology
universe u
variable {G : Type} [Group G] (p : ℕ) [Fact p.Prime]
variable [Fintype G]

theorem GroundTheory.GroupCoh.tateAcyclic_cohTrivial_of_isZero_neg_two_of_nsmul_eq_zero {p : ℕ} [Fact p.Prime]
    (hG : IsPGroup p G) (M : Rep ℤ G) (hM : ∀ x : M, p • x = 0)
    (h : IsZero (tateCohomology M (-2))) : TateAcyclic M ∧ CohTrivial M := by sorry
