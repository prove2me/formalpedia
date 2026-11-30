-- Prove2me | Theorems.hex_95.hex_ff.Thm_P2M_Domain_Recursive_primrec_pow__b7c4b4716204
-- name    : P2M_Domain_Recursive_primrec_pow__b7c4b4716204
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:04:47.583358+00:00
-- url     : https://prove2.me/theorems/95ff70b2-24bb-47cf-874b-9c8e36ae894c
-- title:
--   P2 M Domain Recursive primrec pow  b7c4b4716204: P2 M Domain Recursive primrec pow  b7c4b4716204
-- statement:
--   `fun n => f n ^ g n` is primitive recursive.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L847-L850
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L847-L850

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

theorem P2M_Domain_Recursive_primrec_pow__b7c4b4716204 {f g : ℕ → ℕ} (hf : Nat.Primrec f) (hg : Nat.Primrec g) :
    Nat.Primrec (fun n => f n ^ g n) := by sorry

alias «Domain».«Recursive».«primrec_pow₂» := P2M_Domain_Recursive_primrec_pow__b7c4b4716204
