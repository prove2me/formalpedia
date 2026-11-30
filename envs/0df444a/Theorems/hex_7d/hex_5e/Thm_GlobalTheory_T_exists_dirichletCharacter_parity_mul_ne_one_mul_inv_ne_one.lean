-- Prove2me | Theorems.hex_7d.hex_5e.Thm_GlobalTheory_T_exists_dirichletCharacter_parity_mul_ne_one_mul_inv_ne_one
-- name    : GlobalTheory.T.exists_dirichletCharacter_parity_mul_ne_one_mul_inv_ne_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:19:16.72815+00:00
-- url     : https://prove2.me/theorems/7d5ec407-1b98-5efe-8d1a-de963a69530e
-- title:
--   T: exists dirichlet Character parity mul ne one mul inv ne one
-- statement:
--   The T construction uses the exists dirichlet Character parity mul ne one mul inv ne one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsCharParityMulNeOneMulInvNeOneStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsCharParityMulNeOneMulInvNeOneStatement.lean#L5-L6

import Mathlib
import Definitions.hex_33.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCharParityMulNeOneMulInvNeOne
import Mathlib
import Definitions.hex_8b.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCharParityMulNeOneMulInvNeOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_dirichletCharacter_parity_mul_ne_one_mul_inv_ne_one : ∀ (N r : ℕ) (χ : DirichletCharacter ℂ N) (sg : ℂ), 0 < N → r.Prime → 7 ≤ r → r ∣ N → (sg = 1 ∨ sg = -1) → ∃ θ : DirichletCharacter ℂ N, θ (-1) = sg ∧ θ * χ ≠ 1 ∧ θ * χ⁻¹ ≠ 1 := by sorry
