-- Prove2me | Theorems.hex_b1.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_BdDivides_proof_c0e4ba8a6a3b
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_BdDivides_proof_c0e4ba8a6a3b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:50:30.412878+00:00
-- url     : https://prove2.me/theorems/b1f11133-a5af-5053-b866-606aca8c5e65
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit Bd Divides proof c0e4ba8a6a3b: P2 M Ground Theory Heights  Heights Analytic Limit Bd Divides proof c0e4ba8a6a3b
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit Bd Divides proof c0e4ba8a6a3b construction uses the P2 M Ground Theory Heights  Heights Analytic Limit Bd Divides proof c0e4ba8a6a3b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PBdDivides.lean#L12-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PBdDivides.lean#L12-L52

import Mathlib
import Definitions.hex_10.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StRegSectionParts
import Definitions.hex_c1.hex_8d.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_SNCAtlas
import Definitions.hex_38.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PBdDivides
import Theorems.hex_05.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_ConvergenceRate_proof_cb615c5b80b4
import Theorems.hex_fc.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_ConvergenceSigned_proof_f96141aa57a0
import Theorems.hex_33.hex_37.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_EnergySum_proof_8c8ac0b7b261
import Theorems.hex_6a.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_TelescopingFamily_proof_620a6ef5de6f
import Theorems.hex_f9.hex_29.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_Telescoping_proof_3d108e34d8f5

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open ReciprocityTheory.AnForm.M (FinHolAtlas IsCompatChart)
open ReciprocityTheory.AnForm.A (coordDiv)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (RegChartData RegCharts)

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_BdDivides_proof_c0e4ba8a6a3b (hdiv : CoordDivDivisible.Statement) : BdDivides.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«BdDivides».«proof» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_BdDivides_proof_c0e4ba8a6a3b
