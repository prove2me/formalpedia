-- Prove2me | Theorems.hex_d7.hex_25.Thm_NUS_Bernoulli_var_option
-- name    : NUS.Bernoulli.var_option
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:49:57.280561+00:00
-- url     : https://prove2.me/theorems/d725ee6d-01ea-448a-ad20-7c6c8394ee33
-- title:
--   Bernoulli: var option
-- statement:
--   Variance decomposition after exposing the distinguished coordinate of `Option i`.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L465-L475
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L465-L475

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
set_option autoImplicit false
open NUS
universe u
open NUS.Bernoulli
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

theorem NUS.Bernoulli.var_option {i : Type*} [Fintype i] [DecidableEq i] [DecidableEq (Option i)]
    (θ : ℝ) (F : (Option i → Bool) → ℝ) :
    var θ F =
      θ * var θ (fun a : i → Bool => F (optionOutcome true a))
      + (1 - θ) * var θ (fun a : i → Bool => F (optionOutcome false a))
      + θ * (1 - θ) *
        (expect θ (fun a : i → Bool => F (optionOutcome true a))
          - expect θ (fun a : i → Bool => F (optionOutcome false a))) ^ 2 := by sorry
