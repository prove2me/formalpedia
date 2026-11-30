-- Prove2me | Theorems.hex_8f.hex_7a.Thm_NUS_Bernoulli_expect_option
-- name    : NUS.Bernoulli.expect_option
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:37:00.277933+00:00
-- url     : https://prove2.me/theorems/8f7ac010-93a7-4224-a13a-ee2004523e98
-- title:
--   Bernoulli: expect option
-- statement:
--   Splitting product-Bernoulli expectation at the distinguished `Option` coordinate.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L160-L176
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L160-L176

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
set_option autoImplicit false
open NUS
universe u
open NUS.Bernoulli
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

theorem NUS.Bernoulli.expect_option {i : Type*} [Fintype i] [DecidableEq i] [DecidableEq (Option i)] (θ : ℝ)
    (F : (Option i → Bool) → ℝ) :
    expect θ F = θ * expect θ (fun a : i → Bool => F (optionOutcome true a))
      + (1 - θ) * expect θ (fun a : i → Bool => F (optionOutcome false a)) := by sorry
