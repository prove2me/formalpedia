-- Prove2me | Theorems.hex_4c.hex_47.Thm_Domain_Recursive_primrec_tabCode
-- name    : Domain.Recursive.primrec_tabCode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:55:22.106444+00:00
-- url     : https://prove2.me/theorems/4c47d4b8-eea0-5902-8956-7f7de4385969
-- title:
--   Recursive: primrec tab Code
-- statement:
--   `tabCode g · ·` is primitive recursive in `(a, B)` (coded `pair a B`), whenever `g` is.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L2054-L2057
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L2054-L2057

import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.List.Basic
import Mathlib.Computability.Partrec
import Mathlib.Tactic.Ring
import Definitions.hex_70.hex_0a.Def_Scott1980_Neighborhood_Exercise722Regular
import Definitions.hex_0c.hex_5b.Def_Scott1980_Neighborhood_Exercise722Decide
import Definitions.hex_ae.hex_f5.Def_Scott1980_Neighborhood_Exercise722Equiv
import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
set_option autoImplicit true
open Domain Domain.Recursive

theorem Domain.Recursive.primrec_tabCode {g : ℕ → ℕ} (hg : Nat.Primrec g) :
    Nat.Primrec (fun t => tabCode g t.unpair.1 t.unpair.2) := by sorry
