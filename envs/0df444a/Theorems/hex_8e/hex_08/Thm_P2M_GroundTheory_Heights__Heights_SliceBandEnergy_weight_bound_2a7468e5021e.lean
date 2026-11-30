-- Prove2me | Theorems.hex_8e.hex_08.Thm_P2M_GroundTheory_Heights__Heights_SliceBandEnergy_weight_bound_2a7468e5021e
-- name    : P2M_GroundTheory_Heights__Heights_SliceBandEnergy_weight_bound_2a7468e5021e
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:22:09.690267+00:00
-- url     : https://prove2.me/theorems/8e08f84e-b755-47e2-95e5-126904cc0f39
-- title:
--   P2 M Ground Theory Heights  Heights Slice Band Energy weight bound 2a7468e5021e: P2 M Ground Theory Heights  Heights Slice Band Energy weight bound 2a7468e5021e
-- statement:
--   The P2 M Ground Theory Heights  Heights Slice Band Energy weight bound 2a7468e5021e construction uses the P2 M Ground Theory Heights  Heights Slice Band Energy weight bound 2a7468e5021e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceBandEnergy.lean#L111-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceBandEnergy.lean#L111-L126

import Mathlib
import Definitions.hex_86.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceBandEnergy
import Definitions.hex_5d.hex_87.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceBandAbsEnergy
import Definitions.hex_c8.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StLogNormEnergyDensNonneg
import Definitions.hex_75.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceIdeal
import Definitions.hex_d9.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PMaDensLeibniz
import Definitions.hex_91.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffDominated
import Definitions.hex_70.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PFormIntPos
import Definitions.hex_e4.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceBandEnergy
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
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets ReciprocityTheory.AnForm ReciprocityTheory.AnForm.A
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.SliceBandEnergy
variable {n : ℕ}

theorem P2M_GroundTheory_Heights__Heights_SliceBandEnergy_weight_bound_2a7468e5021e {t L v K₀ M : ℝ} (ht : |t| ≤ K₀) (hv : |v| ≤ M) :
    |t - L| * |v| ≤ (M + 1) * (K₀ + 1) ^ 2 + (M + 1) * (K₀ + 1) ^ 2 * |L| ∧
      |t - L| * |v| * |t| ≤ (M + 1) * (K₀ + 1) ^ 2 + (M + 1) * (K₀ + 1) ^ 2 * |L| := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SliceBandEnergy».«weight_bound» := P2M_GroundTheory_Heights__Heights_SliceBandEnergy_weight_bound_2a7468e5021e
