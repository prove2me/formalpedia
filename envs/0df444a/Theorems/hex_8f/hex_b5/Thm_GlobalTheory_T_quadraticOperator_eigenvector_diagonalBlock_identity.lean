-- Prove2me | Theorems.hex_8f.hex_b5.Thm_GlobalTheory_T_quadraticOperator_eigenvector_diagonalBlock_identity
-- name    : GlobalTheory.T.quadraticOperator_eigenvector_diagonalBlock_identity
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:36:13.678731+00:00
-- url     : https://prove2.me/theorems/8fb5130b-05a9-5dfe-858d-fe8533fc35c8
-- title:
--   T: quadratic Operator eigenvector diagonal Block identity
-- statement:
--   The T construction uses the quadratic Operator eigenvector diagonal Block identity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuadraticOperatorEigenvectorDiagonalBlockIdentitStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuadraticOperatorEigenvectorDiagonalBlockIdentitStatement.lean#L7-L8

import Mathlib
import Definitions.hex_41.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuadraticOperatorEigenvectorDiagonalBlockIdentit
import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_8d.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuadraticOperatorEigenvectorDiagonalBlockIdentitStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.HoweR
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.quadraticOperator_eigenvector_diagonalBlock_identity : ∀ (ι M : Type) [Fintype ι] [DecidableEq ι] [AddCommGroup M] [Module ℂ M] (s : ι → Bool) (F : ι → ι → Module.End ℂ M), ∀ (α β x : ℂ) (y : ι → M), (∀ a b, qop F α β a b = 0) → (∀ a, s a = false → y a = 0) → (∀ a, s a = true → ∑ b, F a b (y b) = x • y a) → (∀ j, s j = false → ∑ b, F j b (y b) = 0) → ∀ a, (x ^ 2 - α * x - β) • y a = 0 := by sorry
