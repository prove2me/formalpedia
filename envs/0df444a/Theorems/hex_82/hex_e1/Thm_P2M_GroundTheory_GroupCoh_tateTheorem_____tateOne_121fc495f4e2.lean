-- Prove2me | Theorems.hex_82.hex_e1.Thm_P2M_GroundTheory_GroupCoh_tateTheorem_____tateOne_121fc495f4e2
-- name    : P2M_GroundTheory_GroupCoh_tateTheorem_____tateOne_121fc495f4e2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:48:22.216628+00:00
-- url     : https://prove2.me/theorems/82e19806-958f-587d-94a2-5daf5216735d
-- title:
--   P2 M Ground Theory Group Coh tate Theorem     tate One 121fc495f4e2: P2 M Ground Theory Group Coh tate Theorem     tate One 121fc495f4e2
-- statement:
--   The P2 M Ground Theory Group Coh tate Theorem     tate One 121fc495f4e2 construction uses the P2 M Ground Theory Group Coh tate Theorem     tate One 121fc495f4e2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/TateCohomology/TateCup.lean#L56-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/TateCohomology/TateCup.lean#L56-L65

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
variable {G : Type} [Group G] [Fintype G] (M : Rep ℤ G) (u : groupCohomology M 2)
  (S : Subgroup G) [Fintype S]
variable (h1 : ∀ S : Subgroup G, IsZero (groupCohomology (res S.subtype M) 1))
  (h2 : ∀ S : Subgroup G,
    addOrderOf (groupCohomology.map S.subtype (𝟙 (res S.subtype M)) 2 u) = Nat.card S)
  (h3 : ∀ (S : Subgroup G) (y : groupCohomology (res S.subtype M) 2),
    ∃ m : ℤ, y = m • groupCohomology.map S.subtype (𝟙 (res S.subtype M)) 2 u)
include h1 h2 h3

theorem P2M_GroundTheory_GroupCoh_tateTheorem_____tateOne_121fc495f4e2 :
    (eqToHom (congrArg (tateCohomology (res S.subtype M)) (show (0 : ℤ) + 1 + 1 = 2 by norm_num))).hom
      ((TateCohomology.δ ((shortExact_res S.subtype).2 (splittingSES_shortExact M u)) (0 + 1)).hom
        ((TateCohomology.δ (augTrivSES_res_shortExact ℤ S.subtype) 0).hom (tateOne ℤ S))) =
      tateResClass M u S := by sorry

alias «GroundTheory».«GroupCoh».«tateTheorem_δ_δ_tateOne» := P2M_GroundTheory_GroupCoh_tateTheorem_____tateOne_121fc495f4e2
