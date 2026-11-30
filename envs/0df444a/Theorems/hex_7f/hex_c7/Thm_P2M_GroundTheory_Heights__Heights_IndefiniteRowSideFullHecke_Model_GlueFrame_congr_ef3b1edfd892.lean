-- Prove2me | Theorems.hex_7f.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_GlueFrame_congr_ef3b1edfd892
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_GlueFrame_congr_ef3b1edfd892
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:29:56.635067+00:00
-- url     : https://prove2.me/theorems/7fc78578-b294-5ca2-bff1-432216b8bc66
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Model Glue Frame congr ef3b1edfd892: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Model Glue Frame congr ef3b1e
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Model Glue Frame congr ef3b1edfd892 construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Model Glue Frame congr ef3b1edfd892 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/GlueBundlesSecondOfFirst.lean#L121-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/GlueBundlesSecondOfFirst.lean#L121-L126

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
variable {X : Scheme.{0}} {ι : Type}

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_GlueFrame_congr_ef3b1edfd892 (U : X.Opens) (Xp : ι → Scheme.{0}) (q : ∀ p, Xp p ⟶ X) {G : Scheme.{0}}
    {t t' : G ⟶ U} {r r' : ∀ p, G ⟶ Xp p} (ht : t = t') (hr : r = r')
    (h : ∀ p, t ≫ U.ι = r p ≫ q p) (h' : ∀ p, t' ≫ U.ι = r' p ≫ q p) :
    GlueFrame U Xp q t r h ↔ GlueFrame U Xp q t' r' h' := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«Model».«GlueFrame».«congr» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_GlueFrame_congr_ef3b1edfd892
