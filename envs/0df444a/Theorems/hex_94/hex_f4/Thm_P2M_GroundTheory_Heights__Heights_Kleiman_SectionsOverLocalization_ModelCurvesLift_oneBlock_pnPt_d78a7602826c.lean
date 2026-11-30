-- Prove2me | Theorems.hex_94.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelCurvesLift_oneBlock_pnPt_d78a7602826c
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelCurvesLift_oneBlock_pnPt_d78a7602826c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:28:19.953938+00:00
-- url     : https://prove2.me/theorems/94f4422d-9be5-5c26-9394-85b2c477c599
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Model Curves Lift one Block pn Pt d78a7602826c: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Model Curv
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Model Curves Lift one Block pn Pt d78a7602826c construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Model Curves Lift one Block pn Pt d78a7602826c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/OneBlockPnPt.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/OneBlockPnPt.lean#L19-L23

import Mathlib
import Definitions.hex_e8.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_BaseComap
import Definitions.hex_31.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_OneBlockPnPt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver)

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelCurvesLift_oneBlock_pnPt_d78a7602826c (F : Type) [Field F] :
    IndefiniteRowSideFullHecke.Kleiman2.oneBlock (IndefiniteRowSideFullHecke.Kleiman2.blockVec (IndefiniteRowSideFullHecke.Kleiman2.pnPt F 1) () ∘ (Equiv.refl (Fin (1 + 1))).symm) =
      IndefiniteRowSideFullHecke.Kleiman2.pnPt F 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«ModelCurvesLift».«oneBlock_pnPt» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelCurvesLift_oneBlock_pnPt_d78a7602826c
