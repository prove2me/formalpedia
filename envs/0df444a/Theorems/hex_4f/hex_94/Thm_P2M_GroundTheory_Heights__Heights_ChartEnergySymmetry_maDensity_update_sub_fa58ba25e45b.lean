-- Prove2me | Theorems.hex_4f.hex_94.Thm_P2M_GroundTheory_Heights__Heights_ChartEnergySymmetry_maDensity_update_sub_fa58ba25e45b
-- name    : P2M_GroundTheory_Heights__Heights_ChartEnergySymmetry_maDensity_update_sub_fa58ba25e45b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T00:19:26.994834+00:00
-- url     : https://prove2.me/theorems/4f94808c-c9e0-48b7-b33f-8e053ed8d671
-- title:
--   P2 M Ground Theory Heights  Heights Chart Energy Symmetry ma Density update sub fa58ba25e45b: P2 M Ground Theory Heights  Heights Chart Energy Symmetry ma Density update sub fa58ba25e45b
-- statement:
--   The P2 M Ground Theory Heights  Heights Chart Energy Symmetry ma Density update sub fa58ba25e45b construction uses the P2 M Ground Theory Heights  Heights Chart Energy Symmetry ma Density update sub fa58ba25e45b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PChartEnergySymm.lean#L46-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PChartEnergySymm.lean#L46-L55

import Mathlib
import Definitions.hex_dd.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsChartEnergySymm
import Definitions.hex_9f.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsChartIbpSymm
import Definitions.hex_fc.hex_46.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PChartEnergySwap
import Definitions.hex_ea.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_NotLtLtOfMemMinimalPrimes
import Definitions.hex_d4.hex_f3.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_MdiscSt
import Definitions.hex_d8.hex_fc.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PChartEnergySymm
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
open GroundTheory.Heights₂.Heights.ChartEnergySymmetry

theorem P2M_GroundTheory_Heights__Heights_ChartEnergySymmetry_maDensity_update_sub_fa58ba25e45b {D : ℕ} (Φ : Fin D → (Fin D → ℂ) → ℝ) (p : Fin D) {f g : (Fin D → ℂ) → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (y : Fin D → ℂ) :
    maDensity (Function.update Φ p f) y - maDensity (Function.update Φ p g) y =
      maDensity (Function.update Φ p fun y' => f y' - g y') y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChartEnergySymmetry».«maDensity_update_sub» := P2M_GroundTheory_Heights__Heights_ChartEnergySymmetry_maDensity_update_sub_fa58ba25e45b
