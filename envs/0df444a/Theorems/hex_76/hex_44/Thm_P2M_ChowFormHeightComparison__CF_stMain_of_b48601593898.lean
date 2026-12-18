-- Prove2me | Theorems.hex_76.hex_44.Thm_P2M_ChowFormHeightComparison__CF_stMain_of_b48601593898
-- name    : P2M_ChowFormHeightComparison__CF_stMain_of_b48601593898
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:42:46.430411+00:00
-- url     : https://prove2.me/theorems/764462b0-b126-5a5f-b428-effd840cfa15
-- title:
--   P2 M Chow Form Height Comparison  CF st Main of b48601593898: P2 M Chow Form Height Comparison  CF st Main of b48601593898
-- statement:
--   The P2 M Chow Form Height Comparison  CF st Main of b48601593898 construction uses the P2 M Chow Form Height Comparison  CF st Main of b48601593898 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/IsClosedOfCoheight.lean#L673-L677
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/IsClosedOfCoheight.lean#L673-L677

import Definitions.hex_b7.hex_52.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_SpecializesIff
import Definitions.hex_e5.hex_26.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_IsProjPrimeOfRelComps
import Definitions.hex_9d.hex_08.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_ResGAppLE
import Definitions.hex_fd.hex_29.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_LeDimQuotientHorizontal
import Definitions.hex_1d.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ResidueDegreeOfIsClosedImmersion_506cfde0f956a738
import Definitions.hex_14.hex_dd.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PCharacterised
import Definitions.hex_9a.hex_d0.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_IsClosedOfCoheight
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_89.hex_9d.Thm_GlobalTheory_JetSer_FrameChange_hMul
import Theorems.hex_bc.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_IsMultiHomog_specFirst_e9679426b5b5
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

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
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF

theorem P2M_ChowFormHeightComparison__CF_stMain_of_b48601593898 (hV : StVert) (hA : StArch) (hR : GroundTheory.Heights₂.Heights.ChowHeightRecursion.Statement)
    (hS : GroundTheory.Heights₂.Heights.ChowFormSection.Statement) (hMul : GroundTheory.Heights₂.Heights.ChowHeightMul.Statement)
    (hPt : GroundTheory.Heights₂.Heights.ProjPrimeHasPoint.Statement) : StMain := by sorry

alias «ChowFormHeightComparison₂».«CF».«stMain_of» := P2M_ChowFormHeightComparison__CF_stMain_of_b48601593898
