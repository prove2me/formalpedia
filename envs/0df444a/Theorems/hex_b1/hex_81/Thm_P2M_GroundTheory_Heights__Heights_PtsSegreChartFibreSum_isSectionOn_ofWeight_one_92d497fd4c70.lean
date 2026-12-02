-- Prove2me | Theorems.hex_b1.hex_81.Thm_P2M_GroundTheory_Heights__Heights_PtsSegreChartFibreSum_isSectionOn_ofWeight_one_92d497fd4c70
-- name    : P2M_GroundTheory_Heights__Heights_PtsSegreChartFibreSum_isSectionOn_ofWeight_one_92d497fd4c70
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T09:42:27.969799+00:00
-- url     : https://prove2.me/theorems/b181222a-e8d2-521f-b052-5a2492829fb8
-- title:
--   P2 M Ground Theory Heights  Heights Pts Segre Chart Fibre Sum is Section On of Weight one 92d497fd4c70: P2 M Ground Theory Heights  Heights Pts Segre Chart Fibre Sum is Section On of Weight one 92d497
-- statement:
--   The P2 M Ground Theory Heights  Heights Pts Segre Chart Fibre Sum is Section On of Weight one 92d497fd4c70 construction uses the P2 M Ground Theory Heights  Heights Pts Segre Chart Fibre Sum is Section On of Weight one 92d497fd4c70 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PPtsSegreChartFibreSum.lean#L176-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PPtsSegreChartFibreSum.lean#L176-L187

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
variable {K : Type*} [Fintype K] [DecidableEq K] {ι : K → Type*} [∀ k, Fintype (ι k)]
omit [DecidableEq K]

theorem P2M_GroundTheory_Heights__Heights_PtsSegreChartFibreSum_isSectionOn_ofWeight_one_92d497fd4c70 {P : Ideal (MRing ι)} (hP : P.IsPrime) (g : ((Σ k, ι k) → ℂ) → ℝ)
    (hg : ∀ (c : K → ℂ) z, (∀ k, c k ≠ 0) → g (fun p => c p.1 * z p) = g z) :
    IsSectionOn P (HermLine.ofWeight g hg) 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«PtsSegreChartFibreSum».«isSectionOn_ofWeight_one» := P2M_GroundTheory_Heights__Heights_PtsSegreChartFibreSum_isSectionOn_ofWeight_one_92d497fd4c70
