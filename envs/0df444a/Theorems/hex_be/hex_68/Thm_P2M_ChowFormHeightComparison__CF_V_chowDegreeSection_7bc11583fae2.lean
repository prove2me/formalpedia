-- Prove2me | Theorems.hex_be.hex_68.Thm_P2M_ChowFormHeightComparison__CF_V_chowDegreeSection_7bc11583fae2
-- name    : P2M_ChowFormHeightComparison__CF_V_chowDegreeSection_7bc11583fae2
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T18:50:50.789917+00:00
-- url     : https://prove2.me/theorems/be688770-928f-5aef-8269-e04e3e87a004
-- title:
--   P2 M Chow Form Height Comparison  CF V chow Degree Section 7bc11583fae2: P2 M Chow Form Height Comparison  CF V chow Degree Section 7bc11583fae2
-- statement:
--   The P2 M Chow Form Height Comparison  CF V chow Degree Section 7bc11583fae2 construction uses the P2 M Chow Form Height Comparison  CF V chow Degree Section 7bc11583fae2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/ChowDegreeSection.lean#L19-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/ChowDegreeSection.lean#L19-L29

import Definitions.hex_2f.hex_d3.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_DimClosureAddOneLe
import Definitions.hex_1a.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChartResidueDegreeAlgClosedClosed
import Definitions.hex_f9.hex_78.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_ChowDegreeSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField MvPolynomial IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Cartier
open GroundTheory.Heights₂.Heights (IsProjPrime IsHomogIdeal IsRelevant relComps localMult chowDegree reduceMod divCycle)
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.V
open GroundTheory.Heights₂.Heights GlobalTheory.CompanionTheory.Ar.Short.ChowClosing

theorem P2M_ChowFormHeightComparison__CF_V_chowDegreeSection_7bc11583fae2 : ObjectsChow.ChowDegreeSection.Statement := by sorry

alias «ChowFormHeightComparison₂».«CF».«V».«chowDegreeSection» := P2M_ChowFormHeightComparison__CF_V_chowDegreeSection_7bc11583fae2
