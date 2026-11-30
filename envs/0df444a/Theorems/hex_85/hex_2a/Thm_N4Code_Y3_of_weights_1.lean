-- Prove2me | Theorems.hex_85.hex_2a.Thm_N4Code_Y3_of_weights_1
-- name    : N4Code.Y3_of_weights_1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:10:05.753976+00:00
-- url     : https://prove2.me/theorems/852a31ca-0a40-58b1-9037-71c599cfa816
-- title:
--   N4 Code: Y3 of weights 1
-- statement:
--   The weight form of a Y₃¹ witness (paper eqs. y31–y33, published
--   (162)–(164)): the three weight conditions force d₂ = d₀ ≤ d₁, d₄.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L876-L904
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L876-L904

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.Y3_of_weights_1 {n : ℕ} (C : Code n) (t : Fin n) (y : Word n)
    (hcol : C t = col1) (h07 : Columns07 C) (hyt : y t = true)
    (hEq : 2 * (w_i C 2 y + w_i C 3 y + w_i C 6 y + w_i C 7 y) =
        count C 2 + count C 3 + count C 6 + count C 7)
    (hLe2 : 2 * (w_i C 4 y + w_i C 5 y + w_i C 6 y + w_i C 7 y) ≤
        count C 4 + count C 5 + count C 6 + count C 7)
    (hLe4 : 2 * (w_i C 1 y + w_i C 3 y + w_i C 5 y + w_i C 7 y) ≤
        count C 1 + count C 3 + count C 5 + count C 7) :
    Y3 C t y := by sorry
