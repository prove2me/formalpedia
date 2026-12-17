-- Prove2me | Theorems.hex_b8.hex_76.Thm_P2M_ChowFormHeightComparison__CF_M_dualNorm_pos_2b73035c4161
-- name    : P2M_ChowFormHeightComparison__CF_M_dualNorm_pos_2b73035c4161
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:59:17.787932+00:00
-- url     : https://prove2.me/theorems/b876c701-9f97-5429-aecb-be5860a96eb1
-- title:
--   P2 M Chow Form Height Comparison  CF M dual Norm pos 2b73035c4161: P2 M Chow Form Height Comparison  CF M dual Norm pos 2b73035c4161
-- statement:
--   The P2 M Chow Form Height Comparison  CF M dual Norm pos 2b73035c4161 construction uses the P2 M Chow Form Height Comparison  CF M dual Norm pos 2b73035c4161 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/IsClosedOfCoheight.lean#L47-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/IsClosedOfCoheight.lean#L47-L59

import Definitions.hex_b7.hex_52.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_SpecializesIff
import Definitions.hex_e5.hex_26.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_IsProjPrimeOfRelComps
import Definitions.hex_9d.hex_08.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_ResGAppLE
import Definitions.hex_fd.hex_29.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_LeDimQuotientHorizontal
import Definitions.hex_1d.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ResidueDegreeOfIsClosedImmersion_506cfde0f956a738
import Definitions.hex_14.hex_dd.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PCharacterised
import Definitions.hex_9a.hex_d0.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_IsClosedOfCoheight
import Theorems.hex_bc.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_IsMultiHomog_specFirst_e9679426b5b5
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField MvPolynomial IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory GlobalTheory.Points GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier
open GroundTheory.Heights₂.Heights (IsProjPrime IsChowForm IsMultiHomog relComps localMult chowDegree reduceMod
  HermNorm ArchData fsLog cycleIntegral fundCycle chowHt divCycle vertTerm specFirst)
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.M

theorem P2M_ChowFormHeightComparison__CF_M_dualNorm_pos_2b73035c4161 {m : ℕ} (h : HermNorm m) {y : Fin m → ℂ} (hy : y ≠ 0) : 0 < h.dualNorm y := by sorry

alias «ChowFormHeightComparison₂».«CF».«M».«dualNorm_pos» := P2M_ChowFormHeightComparison__CF_M_dualNorm_pos_2b73035c4161
