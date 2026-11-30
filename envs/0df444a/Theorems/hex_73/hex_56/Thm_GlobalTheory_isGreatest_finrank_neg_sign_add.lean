-- Prove2me | Theorems.hex_73.hex_56.Thm_GlobalTheory_isGreatest_finrank_neg_sign_add
-- name    : GlobalTheory.isGreatest_finrank_neg_sign_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:28:03.75839+00:00
-- url     : https://prove2.me/theorems/73564bc2-a9b4-5edb-a292-34e820acb3f0
-- title:
--   Global Theory: is Greatest finrank neg sign add
-- statement:
--   The Global Theory construction uses the is Greatest finrank neg sign add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/L2OpNormConjTransposeExpMulSignMulExpSubLe.lean#L307-L318
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/L2OpNormConjTransposeExpMulSignMulExpSubLe.lean#L307-L318

import Mathlib
import Definitions.hex_e0.hex_49.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_L2OpNormConjTransposeExpMulSignMulExpSubLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
open GlobalTheory
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

theorem GlobalTheory.isGreatest_finrank_neg_sign_add {j : n → ℂ} (hj : ∀ k, j k = 1 ∨ j k = -1)
    {E : Matrix n n ℂ} (hE : ‖E‖ < 1) :
    IsGreatest {d : ℕ | ∃ W : Submodule ℂ (n → ℂ), Module.finrank ℂ W = d ∧
        ∀ x ∈ W, x ≠ 0 → (x ⬝ᵥ (diagonal j + E) *ᵥ star x).re < 0}
      (Finset.univ.filter fun k => j k = -1).card := by sorry
