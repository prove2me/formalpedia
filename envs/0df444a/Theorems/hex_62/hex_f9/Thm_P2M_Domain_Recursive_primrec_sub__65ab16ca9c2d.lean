-- Prove2me | Theorems.hex_62.hex_f9.Thm_P2M_Domain_Recursive_primrec_sub__65ab16ca9c2d
-- name    : P2M_Domain_Recursive_primrec_sub__65ab16ca9c2d
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:50:09.947251+00:00
-- url     : https://prove2.me/theorems/62f918ae-be0d-5e01-a13c-f3e4145f2dd1
-- title:
--   P2 M Domain Recursive primrec sub  65ab16ca9c2d: P2 M Domain Recursive primrec sub  65ab16ca9c2d
-- statement:
--   `fun n => f n - g n` (truncated) is primitive recursive.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L311-L314
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L311-L314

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

theorem P2M_Domain_Recursive_primrec_sub__65ab16ca9c2d {f g : ℕ → ℕ} (hf : Nat.Primrec f) (hg : Nat.Primrec g) :
    Nat.Primrec (fun n => f n - g n) := by sorry

alias «Domain».«Recursive».«primrec_sub₂» := P2M_Domain_Recursive_primrec_sub__65ab16ca9c2d
