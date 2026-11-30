-- Prove2me | Theorems.hex_da.hex_72.Thm_V7_Stage3BelowTwo_triangle_sum
-- name    : V7.Stage3BelowTwo.triangle_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:03:39.332101+00:00
-- url     : https://prove2.me/theorems/da72dfdd-1fee-5b85-b674-b638eb1ae4e4
-- title:
--   Stage3 Below Two: triangle sum
-- statement:
--   The Stage3 Below Two construction uses the triangle sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwo/Identity.lean#L226-L262
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwo/Identity.lean#L226-L262

import Definitions.hex_8a.hex_c9.Def_V7_Proofs_Stage3BelowTwo_Primal
import Definitions.hex_e9.hex_af.Def_V7_Proofs_Stage3BelowTwo_Identity
set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage3BelowTwo

theorem V7.Stage3BelowTwo.triangle_sum {E : Type*} [AddCommMonoid E]
    (f : ℕ → ℕ → E) (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1),
      ∑ l ∈ Finset.range (n - j + 1), f (j + l) j) =
    ∑ r ∈ Finset.range (n + 1),
      ∑ j ∈ Finset.range (r + 1), f r j := by sorry
