-- Prove2me | Theorems.hex_c0.hex_91.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_BdComparison_proof_c1db31e08c0c
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_BdComparison_proof_c1db31e08c0c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:50:05.110347+00:00
-- url     : https://prove2.me/theorems/c0910f7e-09a8-5b8a-8f81-43995d52db6f
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit Bd Comparison proof c1db31e08c0c: P2 M Ground Theory Heights  Heights Analytic Limit Bd Comparison proof c1db31e08c0c
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit Bd Comparison proof c1db31e08c0c construction uses the P2 M Ground Theory Heights  Heights Analytic Limit Bd Comparison proof c1db31e08c0c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PBdComparison.lean#L11-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PBdComparison.lean#L11-L52

import Mathlib
import Definitions.hex_10.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StRegSectionParts
import Definitions.hex_64.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PBdComparison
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
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot logNormSec)
open ReciprocityTheory.AnForm.A (coordDiv)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (RegChartData)

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_BdComparison_proof_c1db31e08c0c (hCC : ChartCont.Statement) (hBI : BddOnInner.Statement) :
    BdComparison.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«BdComparison».«proof» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_BdComparison_proof_c1db31e08c0c
