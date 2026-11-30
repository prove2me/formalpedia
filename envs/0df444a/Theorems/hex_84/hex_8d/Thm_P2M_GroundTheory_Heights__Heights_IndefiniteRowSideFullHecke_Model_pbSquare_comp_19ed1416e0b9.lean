-- Prove2me | Theorems.hex_84.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_pbSquare_comp_19ed1416e0b9
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_pbSquare_comp_19ed1416e0b9
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:29:30.3134+00:00
-- url     : https://prove2.me/theorems/848d90f8-aa3a-5f5e-ac82-73b2f637e7cb
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Model pb Square comp 19ed1416e0b9: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Model pb Square comp 19ed1416e0
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Model pb Square comp 19ed1416e0b9 construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Model pb Square comp 19ed1416e0b9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/GlueBundlesSecondOfFirst.lean#L50-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/GlueBundlesSecondOfFirst.lean#L50-L81

import Mathlib
import Definitions.hex_91.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_Statements
import Definitions.hex_4d.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_IsIsoPullbackObjUnitToUnit
import Definitions.hex_a8.hex_30.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_GlueBundlesSecondOfFirst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Model
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
noncomputable section
variable {A B C D : Scheme.{0}}

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_pbSquare_comp_19ed1416e0b9 {G : Scheme.{0}} (ψ : G ⟶ A) (t : A ⟶ B) (j : B ⟶ D) (k : A ⟶ C)
    (r : C ⟶ D) (h : t ≫ j = k ≫ r) (h' : (ψ ≫ t) ≫ j = (ψ ≫ k) ≫ r) (M : D.Modules) :
    (pbSquare (ψ ≫ t) j (ψ ≫ k) r h' M).hom =
      ((Scheme.Modules.pullbackComp ψ t).app _).inv ≫
        (Scheme.Modules.pullback ψ).map (pbSquare t j k r h M).hom ≫
          ((Scheme.Modules.pullbackComp ψ k).app _).hom := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«Model».«pbSquare_comp» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_pbSquare_comp_19ed1416e0b9
