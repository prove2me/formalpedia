-- Prove2me | Theorems.hex_78.hex_0e.Thm_GlobalTheory_T_weylDeterminantTwistTensor_finiteDimensional_stable
-- name    : GlobalTheory.T.weylDeterminantTwistTensor_finiteDimensional_stable
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T18:19:26.044384+00:00
-- url     : https://prove2.me/theorems/780e7585-3281-542f-9e62-0440908e919e
-- title:
--   T: weyl Determinant Twist Tensor finite Dimensional stable
-- statement:
--   The T construction uses the weyl Determinant Twist Tensor finite Dimensional stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/WeylDeterminantTwistTensorFiniteDimensionalStablStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/WeylDeterminantTwistTensorFiniteDimensionalStablStatement.lean#L7-L8

import Mathlib
import Definitions.hex_85.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeylDeterminantTwistTensorFiniteDimensionalStabl
import Definitions.hex_43.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EvalAtOneExtremalMul
import Definitions.hex_58.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeylDeterminantTwistTensorFiniteDimensionalStablStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.L2.Forms Formalism.L2.Ker GlobalTheory.KJInf MeasureTheory
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.weylDeterminantTwistTensor_finiteDimensional_stable : ∀ (ι : Type) [Fintype ι] (a : ℕ) (lam : ι → DomWeight a) (n : ι → ℕ), FiniteDimensional ℂ (Vn lam n) ∧ ∀ (g : ι → Matrix (Fin a) (Fin a) ℂ), ∀ F ∈ Vn lam n, lft g F ∈ Vn lam n := by sorry
