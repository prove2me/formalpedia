-- Prove2me | Theorems.hex_57.hex_5c.Thm_NUS_half_le_one_sub_pow
-- name    : NUS.half_le_one_sub_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:46:38.342886+00:00
-- url     : https://prove2.me/theorems/575c4ca0-9036-497a-ab9e-259b254cbd50
-- title:
--   NUS: half le one sub pow
-- statement:
--   If `θ d ≥ 1` then `1 - (1-θ)^d ≥ 1/2`.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L417-L424
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L417-L424

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
set_option autoImplicit false
open NUS
universe u

theorem NUS.half_le_one_sub_pow {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {d : ℕ}
    (hd : 1 ≤ θ * d) : (1 / 2 : ℝ) ≤ 1 - (1 - θ) ^ d := by sorry
