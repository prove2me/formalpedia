-- Prove2me | Theorems.hex_d6.hex_15.Thm_P2M_GroundTheory_Brauer_homologyMap_H2__b9b54a63e471
-- name    : P2M_GroundTheory_Brauer_homologyMap_H2__b9b54a63e471
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T13:48:21.578172+00:00
-- url     : https://prove2.me/theorems/d615ea46-58a9-5ff3-838b-bb061a1d8f39
-- title:
--   P2 M Ground Theory Brauer homology Map H2  b9b54a63e471: P2 M Ground Theory Brauer homology Map H2  b9b54a63e471
-- statement:
--   The P2 M Ground Theory Brauer homology Map H2  b9b54a63e471 construction uses the P2 M Ground Theory Brauer homology Map H2  b9b54a63e471 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/Brauer/BaseChangeRestriction.lean#L20-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/Brauer/BaseChangeRestriction.lean#L20-L25

import Mathlib
import Definitions.hex_d9.hex_b5.Def_GroundTheory_Brauer_AbsoluteGalois
import Definitions.hex_02.hex_97.Def_GroundTheory_Brauer_BaseChangeCentralizer
import Definitions.hex_3c.hex_0f.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality
import Definitions.hex_40.hex_2f.Def_GroundTheory_Brauer_BaseChangeRestriction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Brauer
open CategoryTheory groupCohomology GroundTheory.ProfCoh
universe u
variable {k : Type u} [CommRing k] {H : Type u} [Group H] [TopologicalSpace H]
  [IsTopologicalGroup H] {B : Rep.{u} k H} [IsDiscreteRep B]

theorem P2M_GroundTheory_Brauer_homologyMap_H2__b9b54a63e471 {G : Type u} [Group G] {A : Rep.{u} k G}
    (F : inhomogeneousCochains A ⟶ cochainsComplex B) (c : cocycles₂ A) :
    (HomologicalComplex.homologyMap F 2).hom (H2π A c) =
      (cohomologyπ B 2).hom ((HomologicalComplex.cyclesMap F 2).hom ((isoCocycles₂ A).inv.hom c)) := by sorry

alias «GroundTheory».«Brauer».«homologyMap_H2π» := P2M_GroundTheory_Brauer_homologyMap_H2__b9b54a63e471
