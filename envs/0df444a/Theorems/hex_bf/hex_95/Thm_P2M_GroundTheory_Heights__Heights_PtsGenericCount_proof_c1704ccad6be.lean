-- Prove2me | Theorems.hex_bf.hex_95.Thm_P2M_GroundTheory_Heights__Heights_PtsGenericCount_proof_c1704ccad6be
-- name    : P2M_GroundTheory_Heights__Heights_PtsGenericCount_proof_c1704ccad6be
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T12:33:55.617697+00:00
-- url     : https://prove2.me/theorems/bf95bc56-9d20-56b1-b2b7-14158ff17833
-- title:
--   P2 M Ground Theory Heights  Heights Pts Generic Count proof c1704ccad6be: P2 M Ground Theory Heights  Heights Pts Generic Count proof c1704ccad6be
-- statement:
--   The P2 M Ground Theory Heights  Heights Pts Generic Count proof c1704ccad6be construction uses the P2 M Ground Theory Heights  Heights Pts Generic Count proof c1704ccad6be property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PPtsGenericCount.lean#L49-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PPtsGenericCount.lean#L49-L109

import Mathlib
import Definitions.hex_01.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StPtsGenericCount
import Definitions.hex_31.hex_1c.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StGoodChartModel
import Definitions.hex_c7.hex_a7.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StComponentsGenericCount
import Definitions.hex_d8.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StSheetLift
import Definitions.hex_fb.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PDiscriminantSheetCover
import Definitions.hex_44.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PPtsGenericCount
import Theorems.hex_2f.hex_62.Thm_P2M_GroundTheory_Heights__Heights_DiscriminantSheetCover_proof_5b441a837aef
import Theorems.hex_3b.hex_c4.Thm_P2M_GroundTheory_Heights__Heights_MassFinite_proof_4c24bb7a8627
import Theorems.hex_3a.hex_a0.Thm_P2M_GroundTheory_Heights__Heights_NullSmaller_proof_15fa22cfb07c
import Theorems.hex_73.hex_4f.Thm_P2M_GroundTheory_Heights__Heights_ProjectionFormula_proof_7125d6e08770
import Theorems.hex_c7.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_SheetAreaCompare_proof_7fe9fae1c792
import Theorems.hex_97.hex_65.Thm_P2M_GroundTheory_Heights__Heights_SheetSumMeasurable_proof_de88497bcca1
import Theorems.hex_81.hex_52.Thm_P2M_GroundTheory_Heights__Heights_ZeroLocusDimH_proof_0dafe800e45e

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MeasureTheory Filter Topology Matrix ComplexSets
open ReciprocityTheory.ChartRestriction.G.Geo (MRing IsArithVar IsGoodProj mcPts segre fibre IsSheet)
open GroundTheory.Heights₂.Heights.PtsGenericCount
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {e m : ℕ}

theorem P2M_GroundTheory_Heights__Heights_PtsGenericCount_proof_c1704ccad6be (hA : GoodChartModel.Statement) (hB : ComponentsGenericCount.Statement)
    (hC : SheetLift.Statement) : PtsGenericCount.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«PtsGenericCount».«proof» := P2M_GroundTheory_Heights__Heights_PtsGenericCount_proof_c1704ccad6be
