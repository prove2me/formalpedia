-- Prove2me | Theorems.hex_ad.hex_52.Thm_GroundTheory_ProfCoh_conjActionOf_smul
-- name    : GroundTheory.ProfCoh.conjActionOf_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:37:59.318156+00:00
-- url     : https://prove2.me/theorems/ad52b6cf-8b4f-5a3b-b21b-e24cddc54fa8
-- title:
--   Prof Coh: conj Action Of smul
-- statement:
--   The Prof Coh construction uses the conj Action Of smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalEulerCharacteristic/KummerSeq.lean#L183-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalEulerCharacteristic/KummerSeq.lean#L183-L187

import Mathlib
import Definitions.hex_7a.hex_b7.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_H0IsoHomCohomologyClassZero
import Definitions.hex_66.hex_79.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_AdditiveSnake
import Definitions.hex_14.hex_95.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_KummerSeq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory
universe u
noncomputable section
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (N : Subgroup G) [N.Normal] [CompactSpace N] {Γ : Type*} [Group Γ] (π : G →* Γ)
  (hπ : Function.Surjective π) (hker : π.ker ≤ N)

theorem GroundTheory.ProfCoh.conjActionOf_smul (A : Rep.{u} (ULift.{u} ℤ) G) [IsDiscreteRep A] (i : ℕ) (g : G)
    (x : cohomology (Rep.res N.subtype A) i) :
    (letI := conjActionOf N π hπ hker A i; π g • x) = (cohomologyConj A N i g).hom x := by sorry
