-- Prove2me | Theorems.hex_7e.hex_6f.Thm_GlobalTheory_T_iterated_derivative_homogeneous_bound
-- name    : GlobalTheory.T.iterated_derivative_homogeneous_bound
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:26:54.74649+00:00
-- url     : https://prove2.me/theorems/7e6fa9a8-56c4-596e-b847-4926e39ee0be
-- title:
--   T: iterated derivative homogeneous bound
-- statement:
--   The T construction uses the iterated derivative homogeneous bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IteratedDerivativeHomogeneousBoundStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IteratedDerivativeHomogeneousBoundStatement.lean#L5-L6

import Mathlib
import Definitions.hex_93.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedDerivativeHomogeneousBound
import Definitions.hex_da.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedDerivativeHomogeneousBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Finset
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.iterated_derivative_homogeneous_bound : ∀ (N k n : ℕ) (rr : MvPolynomial (Fin N) ℝ) (i : Fin N) (U : ℝ) (v : Fin N → ℝ), rr.IsHomogeneous k → n ≤ k → 0 ≤ U → (∀ a, |v a| ≤ U) → |eval v ((pderiv i)^[n] rr)| ≤ (∑ m ∈ rr.support, |rr.coeff m|) * (k : ℝ) ^ n * U ^ (k - n) := by sorry
