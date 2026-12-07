-- Prove2me | Theorems.hex_7b.hex_b5.Thm_P2M_ChowFormHeightComparison__CF_V_dim_closure_add_one_le_01ad420d4262
-- name    : P2M_ChowFormHeightComparison__CF_V_dim_closure_add_one_le_01ad420d4262
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T18:45:21.18559+00:00
-- url     : https://prove2.me/theorems/7bb5ac19-b88f-528e-b88e-7cbd94ddea0e
-- title:
--   P2 M Chow Form Height Comparison  CF V dim closure add one le 01ad420d4262: P2 M Chow Form Height Comparison  CF V dim closure add one le 01ad420d4262
-- statement:
--   The P2 M Chow Form Height Comparison  CF V dim closure add one le 01ad420d4262 construction uses the P2 M Chow Form Height Comparison  CF V dim closure add one le 01ad420d4262 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/DimClosureAddOneLe.lean#L24-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/DimClosureAddOneLe.lean#L24-L28

import Definitions.hex_4c.hex_2e.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_RangeOfMemSupportPush
import Definitions.hex_3c.hex_cf.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_FinrankEqOfDimZero
import Definitions.hex_2e.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopologicalKrullDimLeZeroOfSubset
import Definitions.hex_7f.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsChowDegreeSection
import Definitions.hex_67.hex_de.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsChowDegreeClosedPoint
import Definitions.hex_16.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_PConeDimComponent
import Definitions.hex_2f.hex_d3.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_DimClosureAddOneLe
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972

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

theorem P2M_ChowFormHeightComparison__CF_V_dim_closure_add_one_le_01ad420d4262 {Z : Scheme.{0}} {z z' : Z} (h : z' ⤳ z) (hne : z ≠ z') :
    topologicalKrullDim (closure {z} : Set Z) + 1 ≤ topologicalKrullDim (closure {z'} : Set Z) := by sorry

alias «ChowFormHeightComparison₂».«CF».«V».«dim_closure_add_one_le» := P2M_ChowFormHeightComparison__CF_V_dim_closure_add_one_le_01ad420d4262
