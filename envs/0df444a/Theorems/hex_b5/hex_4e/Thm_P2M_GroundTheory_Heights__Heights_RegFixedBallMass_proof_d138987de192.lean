-- Prove2me | Theorems.hex_b5.hex_4e.Thm_P2M_GroundTheory_Heights__Heights_RegFixedBallMass_proof_d138987de192
-- name    : P2M_GroundTheory_Heights__Heights_RegFixedBallMass_proof_d138987de192
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T13:47:43.37263+00:00
-- url     : https://prove2.me/theorems/b54e0d79-8623-5f93-a452-18817a5ed47e
-- title:
--   P2 M Ground Theory Heights  Heights Reg Fixed Ball Mass proof d138987de192: P2 M Ground Theory Heights  Heights Reg Fixed Ball Mass proof d138987de192
-- statement:
--   The P2 M Ground Theory Heights  Heights Reg Fixed Ball Mass proof d138987de192 construction uses the P2 M Ground Theory Heights  Heights Reg Fixed Ball Mass proof d138987de192 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PRegFixedBallMass.lean#L43-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PRegFixedBallMass.lean#L43-L111

import Mathlib
import Definitions.hex_0f.hex_8f.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StRegFixedBallMass
import Definitions.hex_d6.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StRegDensNonneg
import Definitions.hex_47.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StStokesOnChart
import Definitions.hex_85.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StChartMassCompact
import Definitions.hex_de.hex_5b.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_CutOffNear
import Definitions.hex_83.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PRegBallMass
import Definitions.hex_45.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PLelongRegularise
import Definitions.hex_a6.hex_f8.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOff
import Definitions.hex_0a.hex_8a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PRegFixedBallMass
import Theorems.hex_09.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_ComplexSets_FibreBound_proof_4038dff927b3
import Theorems.hex_9a.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_ComplexSets_FiniteProjectionCluster_proof_477bb4961448
import Theorems.hex_56.hex_df.Thm_P2M_GroundTheory_Heights__Heights_CutOff_proof_fa25535eea0a
import Theorems.hex_a5.hex_09.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_NormalModelProper_proof_63b250feae60
import Theorems.hex_1f.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_LelongRegularise_proof_dfe9c2a6cf8c
import Theorems.hex_e8.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_RegBallMass_proof_fdc7e2a04306
import Theorems.hex_97.hex_65.Thm_P2M_GroundTheory_Heights__Heights_SheetSumMeasurable_proof_de88497bcca1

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
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets
open scoped ContDiff
noncomputable section
open RegFixedBallMass

theorem P2M_GroundTheory_Heights__Heights_RegFixedBallMass_proof_d138987de192 (hN : RegDensNonneg.Statement) (hS : StokesOnChart.Statement)
    (hL : LogIntegrable.Statement) (hC : ChartMassCompact.Statement) : RegFixedBallMass.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«RegFixedBallMass».«proof» := P2M_GroundTheory_Heights__Heights_RegFixedBallMass_proof_d138987de192
