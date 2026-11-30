-- Prove2me | Theorems.hex_56.hex_6c.Thm_Domain_Recursive_RecDecidable_bForall
-- name    : Domain.Recursive.RecDecidable.bForall
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:58:05.404338+00:00
-- url     : https://prove2.me/theorems/566cbb7c-abcd-41b1-b01f-c8fcf085b4f3
-- title:
--   Rec Decidable: b Forall
-- statement:
--   **Bounded universal quantifier preserves recursive decidability.** If `p` is recursively decidable
--   and `bound` is primitive recursive, then `fun n => ∀ i < bound n, p (pair i n)` is recursively
--   decidable (choice-free).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L1122-L1140
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L1122-L1140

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

theorem Domain.Recursive.RecDecidable.bForall {p : ℕ → Prop} (hp : RecDecidable p) {bound : ℕ → ℕ}
    (hb : Nat.Primrec bound) :
    RecDecidable (fun n => ∀ i, i < bound n → p (Nat.pair i n)) := by sorry
