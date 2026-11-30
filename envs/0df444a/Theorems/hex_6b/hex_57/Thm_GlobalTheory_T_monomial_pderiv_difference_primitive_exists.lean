-- Prove2me | Theorems.hex_6b.hex_57.Thm_GlobalTheory_T_monomial_pderiv_difference_primitive_exists
-- name    : GlobalTheory.T.monomial_pderiv_difference_primitive_exists
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:32:02.352547+00:00
-- url     : https://prove2.me/theorems/6b57eef6-a5b5-5684-b355-bccd7a5dde48
-- title:
--   T: monomial pderiv difference primitive exists
-- statement:
--   The T construction uses the monomial pderiv difference primitive exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MonomialPderivDifferencePrimitiveExistsStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MonomialPderivDifferencePrimitiveExistsStatement.lean#L6-L7

import Mathlib
import Definitions.hex_13.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonomialPderivDifferencePrimitiveExists
import Mathlib
import Definitions.hex_ed.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonomialPderivDifferencePrimitiveExistsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.monomial_pderiv_difference_primitive_exists : ∀ (n : ℕ) (i i' : Fin (n + 1)), i ≠ i' → ∀ (α : Fin (n + 1) →₀ ℕ) (c : ℝ), ∃ J₁ R : MvPolynomial (Fin (n + 1)) ℝ, pderiv i' J₁ - pderiv i J₁ = monomial α c ∧ J₁ = (-(1 / ((α i : ℝ) + 1))) • (X i * monomial α c) + R ∧ ∀ β ∈ R.support, β i' < α i' ∧ ∀ j, j ≠ i → j ≠ i' → β j = α j := by sorry
