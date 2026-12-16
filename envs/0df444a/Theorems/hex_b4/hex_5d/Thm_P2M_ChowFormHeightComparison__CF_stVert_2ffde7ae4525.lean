-- Prove2me | Theorems.hex_b4.hex_5d.Thm_P2M_ChowFormHeightComparison__CF_stVert_2ffde7ae4525
-- name    : P2M_ChowFormHeightComparison__CF_stVert_2ffde7ae4525
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T18:51:22.024784+00:00
-- url     : https://prove2.me/theorems/b45db493-558b-5d34-8237-bffe5459b1b1
-- title:
--   P2 M Chow Form Height Comparison  CF st Vert 2ffde7ae4525: P2 M Chow Form Height Comparison  CF st Vert 2ffde7ae4525
-- statement:
--   The P2 M Chow Form Height Comparison  CF st Vert 2ffde7ae4525 construction uses the P2 M Chow Form Height Comparison  CF st Vert 2ffde7ae4525 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/ChowDegreeSection.lean#L146-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/ChowDegreeSection.lean#L146-L211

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
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF
open V
attribute [local instance] MvPolynomial.gradedAlgebra

theorem P2M_ChowFormHeightComparison__CF_stVert_2ffde7ae4525 (h1 : StPts) (h2 : StPull) (h3 : StDiv) : StVert := by sorry

alias «ChowFormHeightComparison₂».«CF».«stVert» := P2M_ChowFormHeightComparison__CF_stVert_2ffde7ae4525
