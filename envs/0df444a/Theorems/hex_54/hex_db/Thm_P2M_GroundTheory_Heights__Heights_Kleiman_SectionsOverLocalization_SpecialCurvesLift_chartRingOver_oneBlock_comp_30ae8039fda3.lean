-- Prove2me | Theorems.hex_54.hex_db.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SpecialCurvesLift_chartRingOver_oneBlock_comp_30ae8039fda3
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SpecialCurvesLift_chartRingOver_oneBlock_comp_30ae8039fda3
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:13:39.292145+00:00
-- url     : https://prove2.me/theorems/54db5ab6-05a7-5bfe-8309-1007150e69f9
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Special Curves Lift chart Ring Over one Block comp 30ae8039fda3: P2 M Ground Theory Heights  Heights Kleiman Sections Over Locali
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Special Curves Lift chart Ring Over one Block comp 30ae8039fda3 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Special Curves Lift chart Ring Over one Block comp 30ae8039fda3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSpecialCurvesLift.lean#L84-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSpecialCurvesLift.lean#L84-L96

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SpecialCurvesLift_chartRingOver_oneBlock_comp_30ae8039fda3 {S Ω : Type*} [CommRing S] [Field Ω] [Algebra S Ω] {κ κ' : Type}
    (w : κ' → Ω) (e : κ ≃ κ') (j : κ) :
    chartRingOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock (w ∘ e)) (fun _ => j) =
      chartRingOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock w) (fun _ => e j) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«SpecialCurvesLift».«chartRingOver_oneBlock_comp» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SpecialCurvesLift_chartRingOver_oneBlock_comp_30ae8039fda3
