-- Prove2me | Theorems.hex_85.hex_29.Thm_P2M_GroundTheory_Heights__Heights_BranchChartInt_proof_f8d76f8ddfc0
-- name    : P2M_GroundTheory_Heights__Heights_BranchChartInt_proof_f8d76f8ddfc0
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T13:09:18.071955+00:00
-- url     : https://prove2.me/theorems/8529c432-bba5-4371-b767-362f6be52528
-- title:
--   P2 M Ground Theory Heights  Heights Branch Chart Int proof f8d76f8ddfc0: P2 M Ground Theory Heights  Heights Branch Chart Int proof f8d76f8ddfc0
-- statement:
--   The P2 M Ground Theory Heights  Heights Branch Chart Int proof f8d76f8ddfc0 construction uses the P2 M Ground Theory Heights  Heights Branch Chart Int proof f8d76f8ddfc0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PBranchChartInt.lean#L132-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PBranchChartInt.lean#L132-L161

import Mathlib
import Definitions.hex_b6.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StBranchChartInt
import Definitions.hex_bf.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StHolomorphicFibreSumInt
import Definitions.hex_d6.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StBranchSheetAE
import Definitions.hex_5a.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_OsgoodSeparate
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_7e.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PBranchChartInt
import Theorems.hex_e6.hex_73.Thm_P2M_GroundTheory_Heights__Heights_Regular_RiemannExtensionSlices_proof_5560ddb795d4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets ReciprocityTheory.AnForm.A
open scoped ContDiff
noncomputable section
open BranchChartInt

theorem P2M_GroundTheory_Heights__Heights_BranchChartInt_proof_f8d76f8ddfc0 (hA : HolomorphicFibreSumInt.Statement) (hS : BranchSheetAE.Statement)
    (hF : ComplexSets.FibreBound.Statement) : BranchChartInt.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«BranchChartInt».«proof» := P2M_GroundTheory_Heights__Heights_BranchChartInt_proof_f8d76f8ddfc0
