-- Prove2me | Theorems.hex_ce.hex_87.Thm_Domain_Recursive_RecDecidable_and
-- name    : Domain.Recursive.RecDecidable.and
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:50:09.923835+00:00
-- url     : https://prove2.me/theorems/ce87ca98-8f97-55da-beb0-ee54a820dec9
-- title:
--   Rec Decidable: and
-- statement:
--   **Conjunction.** Recursive decidability is closed under `∧` (multiply the `{0,1}` deciders).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L373-L380
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L373-L380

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

theorem Domain.Recursive.RecDecidable.and {p q : ℕ → Prop} (hp : RecDecidable p) (hq : RecDecidable q) :
    RecDecidable (fun n => p n ∧ q n) := by sorry
