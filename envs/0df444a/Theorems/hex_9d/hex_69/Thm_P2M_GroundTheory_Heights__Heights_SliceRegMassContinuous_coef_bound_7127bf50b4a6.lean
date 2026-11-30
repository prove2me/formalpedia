-- Prove2me | Theorems.hex_9d.hex_69.Thm_P2M_GroundTheory_Heights__Heights_SliceRegMassContinuous_coef_bound_7127bf50b4a6
-- name    : P2M_GroundTheory_Heights__Heights_SliceRegMassContinuous_coef_bound_7127bf50b4a6
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:36:05.144143+00:00
-- url     : https://prove2.me/theorems/9d69493b-0f84-584f-8f70-9316d3771cf5
-- title:
--   P2 M Ground Theory Heights  Heights Slice Reg Mass Continuous coef bound 7127bf50b4a6: P2 M Ground Theory Heights  Heights Slice Reg Mass Continuous coef bound 7127bf50b4a6
-- statement:
--   The P2 M Ground Theory Heights  Heights Slice Reg Mass Continuous coef bound 7127bf50b4a6 construction uses the P2 M Ground Theory Heights  Heights Slice Reg Mass Continuous coef bound 7127bf50b4a6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceRegMassContinuous.lean#L53-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceRegMassContinuous.lean#L53-L65

import Mathlib
import Definitions.hex_e7.hex_b2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceRegMassContinuous
import Definitions.hex_62.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceCutOffLimit
import Definitions.hex_0c.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceMassFinite
import Definitions.hex_b5.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSheetFormCompare
import Definitions.hex_75.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceIdeal
import Definitions.hex_46.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceCutChain
import Definitions.hex_91.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffDominated
import Definitions.hex_92.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_GraphChartEventuallyEqSheet
import Definitions.hex_70.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_LogIntegrableOnOfLogIntegrable
import Definitions.hex_15.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceRegMassContinuous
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
open GroundTheory.Heights₂.Heights.SliceRegMassContinuous
variable {n : ℕ}

theorem P2M_GroundTheory_Heights__Heights_SliceRegMassContinuous_coef_bound_7127bf50b4a6 {t ε δ : ℝ} (ht : 0 ≤ t) (hδ : 0 < δ) (hδε : δ ≤ ε) :
    |coefA t ε| ≤ δ⁻¹ ∧ |coefB t ε| ≤ (δ ^ 2)⁻¹ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SliceRegMassContinuous».«coef_bound» := P2M_GroundTheory_Heights__Heights_SliceRegMassContinuous_coef_bound_7127bf50b4a6
