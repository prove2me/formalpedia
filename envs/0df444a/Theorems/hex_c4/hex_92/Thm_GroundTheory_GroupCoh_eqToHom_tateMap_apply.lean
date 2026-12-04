-- Prove2me | Theorems.hex_c4.hex_92.Thm_GroundTheory_GroupCoh_eqToHom_tateMap_apply
-- name    : GroundTheory.GroupCoh.eqToHom_tateMap_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:42:50.923534+00:00
-- url     : https://prove2.me/theorems/c492242b-0542-5f0f-a4a4-a50ff6c85489
-- title:
--   Group Coh: eq To Hom tate Map apply
-- statement:
--   The Group Coh construction uses the eq To Hom tate Map apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/TateCohomology/TateCup.lean#L23-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/TateCohomology/TateCup.lean#L23-L28

import Mathlib
import Definitions.hex_e5.hex_9d.Def_GroundTheory_TateCohomology_TateTheorem
import Definitions.hex_19.hex_79.Def_GroundTheory_TateCohomology_TateCupUnit
import Definitions.hex_d9.hex_0b.Def_GroundTheory_TateCohomology_TateCup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open CategoryTheory MonoidalCategory Limits Rep
open GroundTheory GroundTheory.GroupCoh
universe u
variable {k G : Type u} [CommRing k] [Group G] [Fintype G]

theorem GroundTheory.GroupCoh.eqToHom_tateMap_apply {X Y : Rep.{u} k G} (f : X ⟶ Y) {i j : ℤ} (hij : i = j)
    (x : tateCohomology X i) :
    (eqToHom (congrArg (tateCohomology Y) hij)).hom (((tateCohomologyFunctor i).map f).hom x) =
      ((tateCohomologyFunctor j).map f).hom ((eqToHom (congrArg (tateCohomology X) hij)).hom x) := by sorry
