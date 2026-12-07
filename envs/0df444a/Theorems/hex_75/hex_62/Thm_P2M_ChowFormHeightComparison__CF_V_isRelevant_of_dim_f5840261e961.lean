-- Prove2me | Theorems.hex_75.hex_62.Thm_P2M_ChowFormHeightComparison__CF_V_isRelevant_of_dim_f5840261e961
-- name    : P2M_ChowFormHeightComparison__CF_V_isRelevant_of_dim_f5840261e961
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T18:45:23.524222+00:00
-- url     : https://prove2.me/theorems/7562dace-6874-5526-9e2e-1158d628df85
-- title:
--   P2 M Chow Form Height Comparison  CF V is Relevant of dim f5840261e961: P2 M Chow Form Height Comparison  CF V is Relevant of dim f5840261e961
-- statement:
--   The P2 M Chow Form Height Comparison  CF V is Relevant of dim f5840261e961 construction uses the P2 M Chow Form Height Comparison  CF V is Relevant of dim f5840261e961 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/DimClosureAddOneLe.lean#L49-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/DimClosureAddOneLe.lean#L49-L65

import Definitions.hex_4c.hex_2e.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_RangeOfMemSupportPush
import Definitions.hex_3c.hex_cf.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_FinrankEqOfDimZero
import Definitions.hex_2e.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopologicalKrullDimLeZeroOfSubset
import Definitions.hex_7f.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsChowDegreeSection
import Definitions.hex_67.hex_de.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsChowDegreeClosedPoint
import Definitions.hex_16.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_PConeDimComponent
import Definitions.hex_2f.hex_d3.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_DimClosureAddOneLe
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
open GroundTheory.Heights₂.Heights.ObjectsChow (ChowDegreeSection.Statement ChowDegreeClosedPoint.Statement)
variable {κ : Type} [Field κ] {m : ℕ}

theorem P2M_ChowFormHeightComparison__CF_V_isRelevant_of_dim_f5840261e961 {W : Ideal (MvPolynomial (Fin m) κ)}
    (hW : W ≤ RingHom.ker (constantCoeff : MvPolynomial (Fin m) κ →+* κ))
    (hd : ringKrullDim (MvPolynomial (Fin m) κ ⧸ W) ≠ 0) : IsRelevant W := by sorry

alias «ChowFormHeightComparison₂».«CF».«V».«isRelevant_of_dim» := P2M_ChowFormHeightComparison__CF_V_isRelevant_of_dim_f5840261e961
