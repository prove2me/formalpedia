-- Prove2me | Theorems.hex_86.hex_a7.Thm_N4Code_card_fin_suffix
-- name    : N4Code.card_fin_suffix
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:16:41.478532+00:00
-- url     : https://prove2.me/theorems/86a7da93-bfa1-5a03-a811-875a1fea5225
-- title:
--   N4 Code: card fin suffix
-- statement:
--   A suffix of `Fin n` has the expected cardinality.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L204-L232
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L204-L232

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.card_fin_suffix {a n : ℕ} (h : a ≤ n) :
    (Finset.univ.filter (fun t : Fin n => a ≤ t.val)).card = n - a := by sorry
