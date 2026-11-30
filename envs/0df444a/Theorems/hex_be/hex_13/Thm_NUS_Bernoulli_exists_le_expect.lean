-- Prove2me | Theorems.hex_be.hex_13.Thm_NUS_Bernoulli_exists_le_expect
-- name    : NUS.Bernoulli.exists_le_expect
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:41:01.994788+00:00
-- url     : https://prove2.me/theorems/be134073-4781-4a5c-9f34-30e72e4c20fe
-- title:
--   Bernoulli: exists le expect
-- statement:
--   Averaging: some outcome is at most the mean.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L262-L271
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L262-L271

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
set_option autoImplicit false
open NUS
universe u
open NUS.Bernoulli
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

theorem NUS.Bernoulli.exists_le_expect {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (F : (ι → Bool) → ℝ) :
    ∃ ω : ι → Bool, F ω ≤ expect θ F := by sorry
