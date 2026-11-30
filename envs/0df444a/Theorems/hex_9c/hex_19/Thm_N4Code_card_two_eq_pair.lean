-- Prove2me | Theorems.hex_9c.hex_19.Thm_N4Code_card_two_eq_pair
-- name    : N4Code.card_two_eq_pair
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:44:39.131202+00:00
-- url     : https://prove2.me/theorems/9c19d8c7-774f-4250-ac30-4c1fe1282c05
-- title:
--   N4 Code: card two eq pair
-- statement:
--   A Finset of cardinality two containing two distinct elements is exactly
--   their pair.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L8002-L8024
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L8002-L8024

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.card_two_eq_pair {α : Type*} [DecidableEq α] {s : Finset α} {a b : α}
    (hcard : s.card = 2) (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) : s = {a, b} := by sorry
