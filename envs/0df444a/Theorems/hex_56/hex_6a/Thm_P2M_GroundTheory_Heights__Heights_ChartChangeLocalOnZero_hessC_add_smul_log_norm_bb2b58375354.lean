-- Prove2me | Theorems.hex_56.hex_6a.Thm_P2M_GroundTheory_Heights__Heights_ChartChangeLocalOnZero_hessC_add_smul_log_norm_bb2b58375354
-- name    : P2M_GroundTheory_Heights__Heights_ChartChangeLocalOnZero_hessC_add_smul_log_norm_bb2b58375354
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:41:55.60398+00:00
-- url     : https://prove2.me/theorems/566a5ddb-cd07-49dc-84a5-8923f3d5403a
-- title:
--   P2 M Ground Theory Heights  Heights Chart Change Local On Zero hess C add smul log norm bb2b58375354: P2 M Ground Theory Heights  Heights Chart Change Local On Zero hess C add smul log norm bb2b583753
-- statement:
--   The P2 M Ground Theory Heights  Heights Chart Change Local On Zero hess C add smul log norm bb2b58375354 construction uses the P2 M Ground Theory Heights  Heights Chart Change Local On Zero hess C add smul log norm bb2b58375354 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PChartChangeLocal.lean#L42-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PChartChangeLocal.lean#L42-L53

import Mathlib
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_30.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StChartChangeLocal
import Definitions.hex_90.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PPosPartLocal
import Definitions.hex_08.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PChartChangeLocal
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
open GroundTheory.Heights₂.Heights.ChartChangeLocalOnZero
variable {D : ℕ}

theorem P2M_GroundTheory_Heights__Heights_ChartChangeLocalOnZero_hessC_add_smul_log_norm_bb2b58375354 (ψ : (Fin D → ℂ) → ℝ) (h : (Fin D → ℂ) → ℂ) (c : ℝ) (z : Fin D → ℂ)
    (hψ : ContDiffAt ℝ 2 ψ z) (hh : AnalyticAt ℂ h z) (hz : h z ≠ 0) :
    ReciprocityTheory.AnForm.hessC (fun w => ψ w + c * Real.log ‖h w‖) z = ReciprocityTheory.AnForm.hessC ψ z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChartChangeLocalOnZero».«hessC_add_smul_log_norm» := P2M_GroundTheory_Heights__Heights_ChartChangeLocalOnZero_hessC_add_smul_log_norm_bb2b58375354
