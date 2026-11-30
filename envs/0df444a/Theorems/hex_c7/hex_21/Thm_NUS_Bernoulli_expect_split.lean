-- Prove2me | Theorems.hex_c7.hex_21.Thm_NUS_Bernoulli_expect_split
-- name    : NUS.Bernoulli.expect_split
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:41:49.173341+00:00
-- url     : https://prove2.me/theorems/c721f38a-062a-5031-8ce7-6f1881263050
-- title:
--   Bernoulli: expect split
-- statement:
--   Expectation splits into an outer expectation over the coordinates satisfying `p`
--   and an inner expectation over the remaining coordinates.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L382-L394
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L382-L394

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
set_option autoImplicit false
open NUS
universe u
open NUS.Bernoulli
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

theorem NUS.Bernoulli.expect_split (θ : ℝ) (p : ι → Prop) [DecidablePred p] (F : (ι → Bool) → ℝ) :
    expect θ F = expect θ (fun a : {i // p i} → Bool =>
      expect θ (fun b : {i // ¬ p i} → Bool => F (merge p a b))) := by sorry
