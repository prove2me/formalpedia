-- Prove2me | Theorems.hex_da.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_PtsSegreChartFibreSum_exists_minimalPrime_of_mem_zeroSet_bec41c23127d
-- name    : P2M_GroundTheory_Heights__Heights_PtsSegreChartFibreSum_exists_minimalPrime_of_mem_zeroSet_bec41c23127d
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T09:42:24.949162+00:00
-- url     : https://prove2.me/theorems/daf5ef8d-a131-5db9-855a-e79bfd12b09d
-- title:
--   P2 M Ground Theory Heights  Heights Pts Segre Chart Fibre Sum exists minimal Prime of mem zero Set bec41c23127d: P2 M Ground Theory Heights  Heights Pts Segre Chart Fibre Sum exists minimal Prime of m
-- statement:
--   The P2 M Ground Theory Heights  Heights Pts Segre Chart Fibre Sum exists minimal Prime of mem zero Set bec41c23127d construction uses the P2 M Ground Theory Heights  Heights Pts Segre Chart Fibre Sum exists minimal Prime of mem zero Set bec41c23127d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PPtsSegreChartFibreSum.lean#L35-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PPtsSegreChartFibreSum.lean#L35-L40

import Mathlib
import Definitions.hex_b9.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StPtsSegreChartFibreSum
import Definitions.hex_40.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StSegreChartZeroSet
import Definitions.hex_51.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StSegreChartProjFinite
import Definitions.hex_e9.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSegreChartDim
import Definitions.hex_fb.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PDiscriminantSheetCover
import Definitions.hex_17.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PFibreBound
import Definitions.hex_5b.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_Assembly
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_06.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterOsgood
import Definitions.hex_71.hex_5d.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PPtsSegreChartFibreSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MeasureTheory Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.Geo (MRing HermLine IsSmoothHerm IsArithVar IsGoodProj IsMultiHomogIdeal IsMultiHomog
  IsSheet IsSectionOn sheetDensity pot segre mcPts bsmul logNorm)
open ComplexSets
open GroundTheory.Heights₂.Heights.PtsSegreChartFibreSum
variable {n d : ℕ}

theorem P2M_GroundTheory_Heights__Heights_PtsSegreChartFibreSum_exists_minimalPrime_of_mem_zeroSet_bec41c23127d {I : Ideal (MvPolynomial (Fin n) ℂ)} {x : Fin n → ℂ}
    (hx : x ∈ zeroSet I) : ∃ J ∈ I.minimalPrimes, x ∈ zeroSet J := by sorry

alias «GroundTheory».«Heights₂».«Heights».«PtsSegreChartFibreSum».«exists_minimalPrime_of_mem_zeroSet» := P2M_GroundTheory_Heights__Heights_PtsSegreChartFibreSum_exists_minimalPrime_of_mem_zeroSet_bec41c23127d
