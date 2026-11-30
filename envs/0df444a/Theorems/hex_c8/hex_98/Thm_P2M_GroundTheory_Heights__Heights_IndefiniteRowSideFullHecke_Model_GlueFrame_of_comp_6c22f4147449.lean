-- Prove2me | Theorems.hex_c8.hex_98.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_GlueFrame_of_comp_6c22f4147449
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_GlueFrame_of_comp_6c22f4147449
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:29:36.419546+00:00
-- url     : https://prove2.me/theorems/c8983570-fbc1-5ccf-bc2e-d024fa33fb1b
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Model Glue Frame of comp 6c22f4147449: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Model Glue Frame of comp 6c
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Model Glue Frame of comp 6c22f4147449 construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Model Glue Frame of comp 6c22f4147449 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/GlueBundlesSecondOfFirst.lean#L98-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/GlueBundlesSecondOfFirst.lean#L98-L113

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
variable {X : Scheme.{0}} {ι : Type} (U : X.Opens) (Xp : ι → Scheme.{0}) (q : ∀ p, Xp p ⟶ X)

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_GlueFrame_of_comp_6c22f4147449 {G₁ G₂ : Scheme.{0}} (ψ : G₁ ⟶ G₂)
    [(Scheme.Modules.pullback ψ).Faithful] (t : G₂ ⟶ U) (r : ∀ p, G₂ ⟶ Xp p)
    (h : ∀ p, t ≫ U.ι = r p ≫ q p) (h₁ : ∀ p, (ψ ≫ t) ≫ U.ι = (ψ ≫ r p) ≫ q p)
    (H : GlueFrame U Xp q (ψ ≫ t) (fun p => ψ ≫ r p) h₁) : GlueFrame U Xp q t r h := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«Model».«GlueFrame».«of_comp» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_GlueFrame_of_comp_6c22f4147449
