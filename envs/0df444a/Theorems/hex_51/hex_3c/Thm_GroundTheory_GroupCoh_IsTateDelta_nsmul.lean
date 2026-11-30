-- Prove2me | Theorems.hex_51.hex_3c.Thm_GroundTheory_GroupCoh_IsTateDelta_nsmul
-- name    : GroundTheory.GroupCoh.IsTateDelta.nsmul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T13:00:09.26828+00:00
-- url     : https://prove2.me/theorems/513c42e4-ebca-4d2e-ac9d-afccc66e2b80
-- title:
--   Is Tate Delta: nsmul
-- statement:
--   The Is Tate Delta construction uses the nsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/TateCohomology/TateSubgroupMaps.lean#L88-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/TateCohomology/TateSubgroupMaps.lean#L88-L94

import Mathlib
import Definitions.hex_d0.hex_14.Def_GroundTheory_TateCohomology_TateUnique
import Definitions.hex_4c.hex_66.Def_GroundTheory_TateCohomology_TateTransport
import Definitions.hex_6e.hex_f9.Def_GroundTheory_TateCohomology_ResCoresZero
import Definitions.hex_cc.hex_a6.Def_GroundTheory_TateCohomology_TateSubgroupMaps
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
variable {k G : Type u} [CommRing k] [Group G]
variable [Fintype G]
open GroundTheory.GroupCoh.IsTateDelta
variable {U V W : Subgroup G} [Fintype U] [Fintype V] [Fintype W]
omit [Fintype G]

theorem GroundTheory.GroupCoh.IsTateDelta.nsmul (m : ℕ)
    {α : ∀ n : ℤ, resFunctor U.subtype ⋙ tateCohomologyFunctor (R := k) n ⟶
      resFunctor V.subtype ⋙ tateCohomologyFunctor n}
    (hα : IsTateDelta α) : IsTateDelta (fun n => m • α n) := by sorry
