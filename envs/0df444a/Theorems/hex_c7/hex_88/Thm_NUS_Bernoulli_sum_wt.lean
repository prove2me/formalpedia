-- Prove2me | Theorems.hex_c7.hex_88.Thm_NUS_Bernoulli_sum_wt
-- name    : NUS.Bernoulli.sum_wt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:01:24.848929+00:00
-- url     : https://prove2.me/theorems/c788b608-780f-487d-82b6-0ca4c7081b01
-- title:
--   Bernoulli: sum wt
-- statement:
--   The weights sum to one.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L145-L152
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L145-L152

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
set_option autoImplicit false
open NUS
universe u
open NUS.Bernoulli
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

theorem NUS.Bernoulli.sum_wt (θ : ℝ) : ∑ ω : ι → Bool, wt θ ω = 1 := by sorry
