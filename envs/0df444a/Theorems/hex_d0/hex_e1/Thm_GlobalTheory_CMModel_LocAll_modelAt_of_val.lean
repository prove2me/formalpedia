-- Prove2me | Theorems.hex_d0.hex_e1.Thm_GlobalTheory_CMModel_LocAll_modelAt_of_val
-- name    : GlobalTheory.CMModel.LocAll.modelAt_of_val
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:05:07.783661+00:00
-- url     : https://prove2.me/theorems/d0e17ce5-1cb0-5262-b091-d567081dacdf
-- title:
--   Loc All: model At of val
-- statement:
--   The Loc All construction uses the model At of val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuadraticTwistCmCurveModelDiscriminantNegPrimeCu.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuadraticTwistCmCurveModelDiscriminantNegPrimeCu.lean#L19-L22

import Mathlib
import Definitions.hex_6b.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumOfIsIntegersLattice
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_81.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDiscreteValuationRingValuationSubringAtPrime
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_ef.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationNatCastEqOneOfCoprimeStatement
import Definitions.hex_54.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCubeValuationEqDiscriminantStatement
import Definitions.hex_86.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralJOfNonrealMultiplierStatement
import Definitions.hex_6a.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeierstrassModelUnitDiscriminantAwayFromPStatement
import Definitions.hex_a4.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelAtShortOfSixUnitStatement
import Definitions.hex_3b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdDerivWeierstrassPOverSquaresPowEightMulStatement
import Definitions.hex_f1.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationTwelfthPowerOfCubeStatement
import Definitions.hex_bd.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelAtShortTwistFourMulAddOneStatement
import Definitions.hex_bb.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuadraticTwistCmCurveModelDiscriminantNegPrimeCu
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain WeierstrassCurve GlobalTheory GlobalTheory.Published GlobalTheory.CMModel Formalism.L2.Th1.F
open scoped IntermediateField BigOperators Topology
open GlobalTheory GlobalTheory.CMModel GlobalTheory.CMModel.LocAll

theorem GlobalTheory.CMModel.LocAll.modelAt_of_val {V : ValuationSubring ℂ} {F : IntermediateField ℚ ℂ} {W : WeierstrassCurve ℂ} {D D' : ℂ}
    (h : ModelAt V F W D) (hv : V.valuation D = V.valuation D') : ModelAt V F W D' := by sorry
