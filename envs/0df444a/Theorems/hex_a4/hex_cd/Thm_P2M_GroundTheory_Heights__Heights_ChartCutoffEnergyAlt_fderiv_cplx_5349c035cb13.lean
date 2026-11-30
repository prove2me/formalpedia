-- Prove2me | Theorems.hex_a4.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_ChartCutoffEnergyAlt_fderiv_cplx_5349c035cb13
-- name    : P2M_GroundTheory_Heights__Heights_ChartCutoffEnergyAlt_fderiv_cplx_5349c035cb13
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T04:33:12.292309+00:00
-- url     : https://prove2.me/theorems/a4cde25b-4a0f-4d62-9259-48a04a1d508a
-- title:
--   P2 M Ground Theory Heights  Heights Chart Cutoff Energy Alt fderiv cplx 5349c035cb13: P2 M Ground Theory Heights  Heights Chart Cutoff Energy Alt fderiv cplx 5349c035cb13
-- statement:
--   The P2 M Ground Theory Heights  Heights Chart Cutoff Energy Alt fderiv cplx 5349c035cb13 construction uses the P2 M Ground Theory Heights  Heights Chart Cutoff Energy Alt fderiv cplx 5349c035cb13 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PChartCutoffEnergy.lean#L97-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PChartCutoffEnergy.lean#L97-L101

import Mathlib
import Definitions.hex_d4.hex_f3.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_MdiscSt
import Definitions.hex_c7.hex_b2.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsChartCutoffEnergy
import Definitions.hex_fd.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PChartHessCompare
import Definitions.hex_0f.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PHermFormCompare
import Definitions.hex_fc.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PChartCutoffEnergy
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.AnForm Matrix MeasureTheory Filter
open scoped ComplexOrder
noncomputable section
open GroundTheory.Heights₂.Heights.ChartCutoffEnergyAlt
open ReciprocityTheory.AnForm.A

theorem P2M_GroundTheory_Heights__Heights_ChartCutoffEnergyAlt_fderiv_cplx_5349c035cb13 {D : ℕ} {v : (Fin D → ℂ) → ℝ} {z : Fin D → ℂ} (hv : DifferentiableAt ℝ v z)
    (h : Fin D → ℂ) : fderiv ℝ (cplx v) z h = ((fderiv ℝ v z h : ℝ) : ℂ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChartCutoffEnergyAlt».«fderiv_cplx» := P2M_GroundTheory_Heights__Heights_ChartCutoffEnergyAlt_fderiv_cplx_5349c035cb13
