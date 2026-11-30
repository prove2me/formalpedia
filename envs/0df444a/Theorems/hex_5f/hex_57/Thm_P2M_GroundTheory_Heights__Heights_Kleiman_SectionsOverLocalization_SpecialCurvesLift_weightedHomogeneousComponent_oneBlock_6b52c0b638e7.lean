-- Prove2me | Theorems.hex_5f.hex_57.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SpecialCurvesLift_weightedHomogeneousComponent_oneBlock_6b52c0b638e7
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SpecialCurvesLift_weightedHomogeneousComponent_oneBlock_6b52c0b638e7
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:13:58.458133+00:00
-- url     : https://prove2.me/theorems/5f575411-b0b6-598c-8625-2e661622a79c
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Special Curves Lift weighted Homogeneous Component one Block 6b52c0b638e7: P2 M Ground Theory Heights  Heights Kleiman Sections O
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Special Curves Lift weighted Homogeneous Component one Block 6b52c0b638e7 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Special Curves Lift weighted Homogeneous Component one Block 6b52c0b638e7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSpecialCurvesLift.lean#L34-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSpecialCurvesLift.lean#L34-L51

import Mathlib
import Definitions.hex_40.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastAlt
import Definitions.hex_d3.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MemMIdealOverIff
import Definitions.hex_b1.hex_d9.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTwinRestrictionPoints
import Definitions.hex_ae.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PPrimeFiltrationPoint
import Definitions.hex_9e.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqChartRing
import Definitions.hex_63.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSpecialCurvesLift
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver mConeMapOver chartRingOver)
open IndefiniteRowSideFullHecke.Kleiman2 (locIn modelPts ResField)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.SpecialCurvesLift

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SpecialCurvesLift_weightedHomogeneousComponent_oneBlock_6b52c0b638e7 {R : Type} [CommRing R] {N : ℕ} (d : ℕ)
    (q : NumbersDVR.MRing (fun _ : Unit => Fin (N + 1)) R) :
    weightedHomogeneousComponent (NumbersDVR.blockWeight (fun _ : Unit => Fin (N + 1))) (fun _ => d) q =
      homogeneousComponent d q := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«SpecialCurvesLift».«weightedHomogeneousComponent_oneBlock» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SpecialCurvesLift_weightedHomogeneousComponent_oneBlock_6b52c0b638e7
