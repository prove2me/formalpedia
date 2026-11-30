-- Prove2me | Theorems.hex_73.hex_d8.Thm_P2M_Domain_Recursive_RecDecidable__re_27223779b715
-- name    : P2M_Domain_Recursive_RecDecidable__re_27223779b715
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:50:05.823222+00:00
-- url     : https://prove2.me/theorems/73d8de45-1e9d-5fc4-98b0-24490b650c86
-- title:
--   P2 M Domain Recursive Rec Decidable  re 27223779b715: P2 M Domain Recursive Rec Decidable  re 27223779b715
-- statement:
--   A recursively decidable binary relation is recursively enumerable.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L499-L500
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L499-L500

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

theorem P2M_Domain_Recursive_RecDecidable__re_27223779b715 {r : ℕ → ℕ → Prop} (hr : RecDecidable₂ r) : REPred₂ r := by sorry

alias «Domain».«Recursive».«RecDecidable₂».«re» := P2M_Domain_Recursive_RecDecidable__re_27223779b715
