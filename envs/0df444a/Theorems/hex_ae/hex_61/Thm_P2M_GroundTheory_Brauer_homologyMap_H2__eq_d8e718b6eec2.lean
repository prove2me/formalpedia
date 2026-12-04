-- Prove2me | Theorems.hex_ae.hex_61.Thm_P2M_GroundTheory_Brauer_homologyMap_H2__eq_d8e718b6eec2
-- name    : P2M_GroundTheory_Brauer_homologyMap_H2__eq_d8e718b6eec2
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T13:49:38.16674+00:00
-- url     : https://prove2.me/theorems/ae618520-b632-552c-b2ca-fdb266d54a2c
-- title:
--   P2 M Ground Theory Brauer homology Map H2  eq d8e718b6eec2: P2 M Ground Theory Brauer homology Map H2  eq d8e718b6eec2
-- statement:
--   The P2 M Ground Theory Brauer homology Map H2  eq d8e718b6eec2 construction uses the P2 M Ground Theory Brauer homology Map H2  eq d8e718b6eec2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/Brauer/BaseChangeRestriction.lean#L27-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/Brauer/BaseChangeRestriction.lean#L27-L49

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

theorem P2M_GroundTheory_Brauer_homologyMap_H2__eq_d8e718b6eec2 {G₁ G₂ : Type u} [Group G₁] [Group G₂] {A₁ : Rep.{u} k G₁}
    {A₂ : Rep.{u} k G₂} (F₁ : inhomogeneousCochains A₁ ⟶ cochainsComplex B)
    (F₂ : inhomogeneousCochains A₂ ⟶ cochainsComplex B) (c₁ : cocycles₂ A₁) (c₂ : cocycles₂ A₂)
    (h : ((cochainsComplexι B).f 2).hom ((F₁.f 2).hom ((cochainsIso₂ A₁).inv.hom c₁)) =
      ((cochainsComplexι B).f 2).hom ((F₂.f 2).hom ((cochainsIso₂ A₂).inv.hom c₂))) :
    (HomologicalComplex.homologyMap F₁ 2).hom (H2π A₁ c₁) =
      (HomologicalComplex.homologyMap F₂ 2).hom (H2π A₂ c₂) := by sorry

alias «GroundTheory».«Brauer».«homologyMap_H2π_eq» := P2M_GroundTheory_Brauer_homologyMap_H2__eq_d8e718b6eec2
