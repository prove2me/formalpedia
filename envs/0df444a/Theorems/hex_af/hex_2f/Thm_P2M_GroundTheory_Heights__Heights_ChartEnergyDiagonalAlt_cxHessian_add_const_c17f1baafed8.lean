-- Prove2me | Theorems.hex_af.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_ChartEnergyDiagonalAlt_cxHessian_add_const_c17f1baafed8
-- name    : P2M_GroundTheory_Heights__Heights_ChartEnergyDiagonalAlt_cxHessian_add_const_c17f1baafed8
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:33:39.743926+00:00
-- url     : https://prove2.me/theorems/af2f7fed-6df2-5f6c-a6dc-1e7df473d21b
-- title:
--   P2 M Ground Theory Heights  Heights Chart Energy Diagonal Alt cx Hessian add const c17f1baafed8: P2 M Ground Theory Heights  Heights Chart Energy Diagonal Alt cx Hessian add const c17f1baafed8
-- statement:
--   The P2 M Ground Theory Heights  Heights Chart Energy Diagonal Alt cx Hessian add const c17f1baafed8 construction uses the P2 M Ground Theory Heights  Heights Chart Energy Diagonal Alt cx Hessian add const c17f1baafed8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PChartEnergyDiagonal.lean#L98-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PChartEnergyDiagonal.lean#L98-L104

import Mathlib
import Definitions.hex_6d.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsChartEnergyDiagonal
import Definitions.hex_cb.hex_48.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsChartEnergyInvariant
import Definitions.hex_94.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsChartEnergyCocycle
import Definitions.hex_c9.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PChartEnergyDiagonal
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
open ReciprocityTheory.ChartRestriction.G.Geo Matrix MeasureTheory
open scoped ComplexOrder
noncomputable section
open GroundTheory.Heights₂.Heights.ChartEnergyDiagonalAlt

theorem P2M_GroundTheory_Heights__Heights_ChartEnergyDiagonalAlt_cxHessian_add_const_c17f1baafed8 {D : ℕ} (φ : (Fin D → ℂ) → ℝ) (κ : ℝ) :
    cxHessian (fun y => φ y + κ) = cxHessian φ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChartEnergyDiagonalAlt».«cxHessian_add_const» := P2M_GroundTheory_Heights__Heights_ChartEnergyDiagonalAlt_cxHessian_add_const_c17f1baafed8
