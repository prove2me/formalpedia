-- Prove2me | Theorems.hex_be.hex_f6.Thm_Domain_Recursive_RecDecidable_natEq
-- name    : Domain.Recursive.RecDecidable.natEq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:52:00.954316+00:00
-- url     : https://prove2.me/theorems/bef6d0d0-9edf-41df-9aba-af32e39027d4
-- title:
--   Rec Decidable: nat Eq
-- statement:
--   **Equality of two primitive-recursive functions is recursively decidable.** The `{0,1}`-valued
--   characteristic function is `1 - ((a t - b t) + (b t - a t))` (truncated subtraction), which is `1`
--   exactly when `a t = b t`; primitive recursive via `primrec_sub`/`primrec_add`, and the biconditional
--   is `omega` (which understands truncated subtraction).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L420-L428
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L420-L428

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

theorem Domain.Recursive.RecDecidable.natEq {a b : ℕ → ℕ} (ha : Nat.Primrec a) (hb : Nat.Primrec b) :
    RecDecidable (fun t => a t = b t) := by sorry
