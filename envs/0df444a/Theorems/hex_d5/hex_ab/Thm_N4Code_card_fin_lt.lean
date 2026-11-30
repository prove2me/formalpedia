-- Prove2me | Theorems.hex_d5.hex_ab.Thm_N4Code_card_fin_lt
-- name    : N4Code.card_fin_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:05:44.937792+00:00
-- url     : https://prove2.me/theorems/d5abc02f-9227-47dd-a6aa-f50014b0b37d
-- title:
--   N4 Code: card fin lt
-- statement:
--   The card of `{t : Fin n | t.val < m}` is `m` when `m ≤ n`.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L140-L169
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L140-L169

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.card_fin_lt {m n : ℕ} (h : m ≤ n) :
    (Finset.univ.filter (fun t : Fin n => t.val < m)).card = m := by sorry
