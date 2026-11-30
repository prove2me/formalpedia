-- Prove2me | Theorems.hex_95.hex_fb.Thm_Domain_Recursive_REPred_forall_mem_decodeList
-- name    : Domain.Recursive.REPred.forall_mem_decodeList
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:57:53.816577+00:00
-- url     : https://prove2.me/theorems/95fbb1ed-8503-58b8-8552-98f528c5313e
-- title:
--   REPred: forall mem decode List
-- statement:
--   **Bounded `∀` over a coded list preserves recursive enumerability.** If `p` is r.e. then so is
--   `fun c => ∀ e ∈ decodeList c, p e`: the finite tuple of per-entry witnesses is packed into a single
--   search code `w`, and the `{0,1}` flag `reForallChar` makes the body recursively decidable.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L1312-L1362
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L1312-L1362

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

theorem Domain.Recursive.REPred.forall_mem_decodeList {p : ℕ → Prop} (hp : REPred p) :
    REPred (fun c => ∀ e ∈ decodeList c, p e) := by sorry
