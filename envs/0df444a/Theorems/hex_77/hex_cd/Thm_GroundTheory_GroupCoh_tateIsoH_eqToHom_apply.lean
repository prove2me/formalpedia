-- Prove2me | Theorems.hex_77.hex_cd.Thm_GroundTheory_GroupCoh_tateIsoH_eqToHom_apply
-- name    : GroundTheory.GroupCoh.tateIsoH_eqToHom_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:43:19.166918+00:00
-- url     : https://prove2.me/theorems/77cd6840-741f-5815-8a66-369ad6d39b83
-- title:
--   Group Coh: tate Iso H eq To Hom apply
-- statement:
--   The Group Coh construction uses the tate Iso H eq To Hom apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/TateCohomology/TateCup.lean#L30-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/TateCohomology/TateCup.lean#L30-L35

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

theorem GroundTheory.GroupCoh.tateIsoH_eqToHom_apply (A : Rep.{u} k G) {p₀ p p' : ℤ} (n : ℕ) [NeZero n] (e : p₀ = p)
    (e' : p₀ = p') (hp : p = n) (hp' : p' = n) (w : tateCohomology A p₀) :
    (tateIsoH A p n hp).hom.hom ((eqToHom (congrArg (tateCohomology A) e)).hom w) =
      (tateIsoH A p' n hp').hom.hom ((eqToHom (congrArg (tateCohomology A) e')).hom w) := by sorry
