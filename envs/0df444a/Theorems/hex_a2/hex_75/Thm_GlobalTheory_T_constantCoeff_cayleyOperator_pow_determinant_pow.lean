-- Prove2me | Theorems.hex_a2.hex_75.Thm_GlobalTheory_T_constantCoeff_cayleyOperator_pow_determinant_pow
-- name    : GlobalTheory.T.constantCoeff_cayleyOperator_pow_determinant_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:03:08.909497+00:00
-- url     : https://prove2.me/theorems/a275072f-ea8c-5e31-b541-d2aaa63cbfe9
-- title:
--   T: constant Coeff cayley Operator pow determinant pow
-- statement:
--   The T construction uses the constant Coeff cayley Operator pow determinant pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ConstantCoeffCayleyOperatorPowDeterminantPowStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ConstantCoeffCayleyOperatorPowDeterminantPowStatement.lean#L10-L11

import Mathlib
import Definitions.hex_ef.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConstantCoeffCayleyOperatorPowDeterminantPow
import Mathlib
import Definitions.hex_8c.hex_1f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__InterPolyProdSum_e3635b4e67110d13
import Definitions.hex_ac.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockSymApply
import Definitions.hex_6c.hex_d5.Def_ReciprocityTheory_DualLattices_DetPolyMulCayleyOmegaPow
import Definitions.hex_da.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockGraph
import Definitions.hex_92.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConstantCoeffCayleyOperatorPowDeterminantPowStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.PGsh GlobalTheory.CayleyBlock
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.constantCoeff_cayleyOperator_pow_determinant_pow : ∀ (p q : ℕ), constantCoeff ((cayOp p ℂ ^ q) (cayDet p ℂ ^ q)) = ∏ i ∈ Finset.range p, (((q + i).factorial : ℂ) / i.factorial) := by sorry
