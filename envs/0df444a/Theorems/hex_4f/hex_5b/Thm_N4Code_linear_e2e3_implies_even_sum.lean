-- Prove2me | Theorems.hex_4f.hex_5b.Thm_N4Code_linear_e2e3_implies_even_sum
-- name    : N4Code.linear_e2e3_implies_even_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:17:48.613329+00:00
-- url     : https://prove2.me/theorems/4f5b88eb-f1b5-5e3d-ae25-f0d3eac8f9d8
-- title:
--   N4 Code: linear e2e3 implies even sum
-- statement:
--   d3 = d4 forces n5 + n6 even.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L2988-L2998
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L2988-L2998

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linear_e2e3_implies_even_sum {n3 n5 n6 : ℕ} (y : Word (n3 + n5 + n6))
    (h : dRow (linearCode n3 n5 n6) ⟨2, by decide⟩ y =
      dRow (linearCode n3 n5 n6) ⟨3, by decide⟩ y) :
    Even (n5 + n6) := by sorry
