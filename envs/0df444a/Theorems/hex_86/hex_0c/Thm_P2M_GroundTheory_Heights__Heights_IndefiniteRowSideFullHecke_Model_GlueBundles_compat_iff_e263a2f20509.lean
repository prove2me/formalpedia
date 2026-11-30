-- Prove2me | Theorems.hex_86.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_GlueBundles_compat_iff_e263a2f20509
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_GlueBundles_compat_iff_e263a2f20509
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:29:31.267465+00:00
-- url     : https://prove2.me/theorems/860ccd7b-0fa3-5998-812c-40bd89bc2f71
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Model Glue Bundles compat iff e263a2f20509: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Model Glue Bundles com
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Model Glue Bundles compat iff e263a2f20509 construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Model Glue Bundles compat iff e263a2f20509 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/GlueBundlesSecondOfFirst.lean#L152-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/GlueBundlesSecondOfFirst.lean#L152-L172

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

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_GlueBundles_compat_iff_e263a2f20509 {G V Y Z : Scheme.{0}} (t : G ⟶ V) (j : V ⟶ Z) (r : G ⟶ Y) (q : Y ⟶ Z)
    (g : G ⟶ Z) (e : t ≫ j = g) (e' : r ≫ q = g) (h : t ≫ j = r ≫ q) (E : Z.Modules)
    {E₀ : V.Modules} {Ep : Y.Modules} (α : (Scheme.Modules.pullback j).obj E ≅ E₀)
    (β : (Scheme.Modules.pullback q).obj E ≅ Ep)
    (γ : (Scheme.Modules.pullback r).obj Ep ≅ (Scheme.Modules.pullback t).obj E₀) :
    GroundTheory.Heights₂.Heights.Model.pullbackCompIso e α =
        GroundTheory.Heights₂.Heights.Model.pullbackCompIso e' β ≪≫ γ ↔
      (pbSquare t j r q h E).hom ≫ (Scheme.Modules.pullback r).map β.hom ≫ γ.hom =
        (Scheme.Modules.pullback t).map α.hom := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«Model».«GlueBundles».«compat_iff» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_GlueBundles_compat_iff_e263a2f20509
