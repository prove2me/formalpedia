-- Prove2me | Theorems.hex_d8.hex_68.Thm_GroundTheory_GroupCoh_nsmul_eq_zero_coindShift
-- name    : GroundTheory.GroupCoh.nsmul_eq_zero_coindShift
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T03:16:25.767048+00:00
-- url     : https://prove2.me/theorems/d8689aac-0ac0-4ead-8d17-b3268b08c0cb
-- title:
--   Group Coh: nsmul eq zero coind Shift
-- statement:
--   The Group Coh construction uses the nsmul eq zero coind Shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/TateCohomology/PGroupCohTrivialInt.lean#L92-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/TateCohomology/PGroupCohTrivialInt.lean#L92-L95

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
variable {k G : Type u} [CommRing k] [Group G]

theorem GroundTheory.GroupCoh.nsmul_eq_zero_coindShift (M : Rep.{u} k G) {n : ℕ} (hM : ∀ x : M, n • x = 0) :
    ∀ y : coindShift M, n • y = 0 := by sorry
