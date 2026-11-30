-- Prove2me | Theorems.hex_68.hex_d0.Thm_GroundTheory_GroupCoh_cocycleHom_augIdealSubOne
-- name    : GroundTheory.GroupCoh.cocycleHom_augIdealSubOne
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T03:16:06.141963+00:00
-- url     : https://prove2.me/theorems/68d079a0-a272-582e-b2ed-174d58263eb9
-- title:
--   Group Coh: cocycle Hom aug Ideal Sub One
-- statement:
--   The Group Coh construction uses the cocycle Hom aug Ideal Sub One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/TateCohomology/AugTrivial.lean#L93-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/TateCohomology/AugTrivial.lean#L93-L96

import Mathlib
import Definitions.hex_44.hex_56.Def_GroundTheory_TateCohomology_AugmentationSES
import Definitions.hex_7c.hex_c6.Def_GroundTheory_TateCohomology_CohTrivialBasic
import Definitions.hex_ef.hex_e3.Def_GroundTheory_TateCohomology_AugTrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open CategoryTheory groupCohomology Rep
open GroundTheory GroundTheory.GroupCoh
universe u
variable (k G : Type u) [CommRing k] [Group G]
variable {k G}
variable {A : Rep.{u} k G}

theorem GroundTheory.GroupCoh.cocycleHom_augIdealSubOne (f : cocycles₁ A) (g : G) :
    (cocycleHom f).hom (augIdealSubOne g) = f g := by sorry
