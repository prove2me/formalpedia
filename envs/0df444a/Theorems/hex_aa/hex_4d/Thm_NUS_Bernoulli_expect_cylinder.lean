-- Prove2me | Theorems.hex_aa.hex_4d.Thm_NUS_Bernoulli_expect_cylinder
-- name    : NUS.Bernoulli.expect_cylinder
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:15:09.707484+00:00
-- url     : https://prove2.me/theorems/aa4ddcbe-8f9d-4720-8672-2bf8e97d66e1
-- title:
--   Bernoulli: expect cylinder
-- statement:
--   The probability of a cylinder event: the coordinates in `S` are on and the
--   coordinates in `T` are off.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L306-L363
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L306-L363

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
set_option autoImplicit false
open NUS
universe u
open NUS.Bernoulli
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

theorem NUS.Bernoulli.expect_cylinder (θ : ℝ) (S T : Finset ι) (hd : Disjoint S T) :
    expect θ (fun ω => if (∀ i ∈ S, ω i = true) ∧ (∀ i ∈ T, ω i = false) then (1 : ℝ) else 0)
      = θ ^ S.card * (1 - θ) ^ T.card := by sorry
