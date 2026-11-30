-- Prove2me | Theorems.hex_ab.hex_32.Thm_NUS_Bernoulli_var_eq_expect_sq_sub
-- name    : NUS.Bernoulli.var_eq_expect_sq_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:35:45.68381+00:00
-- url     : https://prove2.me/theorems/ab32a929-2e6c-5d78-a6f0-a17ef1cb9fd4
-- title:
--   Bernoulli: var eq expect sq sub
-- statement:
--   The usual second-moment expression for the finite-sum variance.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L179-L192
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L179-L192

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
set_option autoImplicit false
open NUS
universe u
open NUS.Bernoulli
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

theorem NUS.Bernoulli.var_eq_expect_sq_sub (θ : ℝ) (F : (ι → Bool) → ℝ) :
    var θ F = expect θ (fun ω => (F ω) ^ 2) - (expect θ F) ^ 2 := by sorry
