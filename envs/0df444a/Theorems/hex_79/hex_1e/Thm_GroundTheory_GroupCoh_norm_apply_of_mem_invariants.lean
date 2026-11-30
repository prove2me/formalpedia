-- Prove2me | Theorems.hex_79.hex_1e.Thm_GroundTheory_GroupCoh_norm_apply_of_mem_invariants
-- name    : GroundTheory.GroupCoh.norm_apply_of_mem_invariants
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T03:15:10.479783+00:00
-- url     : https://prove2.me/theorems/791e435d-a19a-488f-87f2-de816fd382aa
-- title:
--   Group Coh: norm apply of mem invariants
-- statement:
--   The Group Coh construction uses the norm apply of mem invariants property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/TateCohomology/Annihilation.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/TateCohomology/Annihilation.lean#L14-L17

import Mathlib
import Definitions.hex_3b.hex_98.Def_GroundTheory_TateCohomology_DimensionShift
import Definitions.hex_5e.hex_d9.Def_GroundTheory_TateCohomology_TateLow
import Definitions.hex_41.hex_97.Def_GroundTheory_TateCohomology_Annihilation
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
open CategoryTheory Limits Rep
universe u
variable {R G : Type u} [CommRing R] [Group G] [Fintype G]

theorem GroundTheory.GroupCoh.norm_apply_of_mem_invariants (A : Rep.{u} R G) {a : A} (ha : a ∈ A.ρ.invariants) :
    A.ρ.norm a = Fintype.card G • a := by sorry
