-- Prove2me | Theorems.hex_5c.hex_56.Thm_GlobalTheory_TSup_evalAt_intVec
-- name    : GlobalTheory.TSup.evalAt_intVec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:53:43.747534+00:00
-- url     : https://prove2.me/theorems/5c569e7c-dfa0-5f37-b5a9-bafa422368f9
-- title:
--   TSup: eval At int Vec
-- statement:
--   The TSup construction uses the eval At int Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MulNormDualWeylTensorEvaluationLeFibreNorm.lean#L15-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MulNormDualWeylTensorEvaluationLeFibreNorm.lean#L15-L25

import Mathlib
import Definitions.hex_f3.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdelicOne
import Definitions.hex_07.hex_07.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_StatementG
import Definitions.hex_be.hex_bc.Def_Formalism_PolynomialDimension_WeylDim
import Definitions.hex_4b.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylOrthonormalBasisValuesAtUnitarySumSqLeOnStatement
import Definitions.hex_2d.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KroneckerProductFamilyMulOneDetStatement
import Definitions.hex_30.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylTensorEvaluationTranslateKroneckerStatement
import Definitions.hex_38.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulNormDualWeylTensorEvaluationLeFibreNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.DualWeyl GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.DefPt MvPolynomial
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.TSup

theorem GlobalTheory.TSup.evalAt_intVec {n : ℕ} (la : Fin n → ℕ) (y : Matrix (Fin n) (Fin n) ℂ) (j : Idx la) :
    evalAt y (map (Int.castRingHom ℂ) (intVec la j)) =
      ∑ i, onMat la i j * evalAt y (((toSpace la).symm (onBasis la i) : nabla la ℂ) : Pol n ℂ) := by sorry
