-- Prove2me | Theorems.hex_4a.hex_09.Thm_P2M_Domain_Recursive_RecDecidable__of_triple_zero_one_char_a50339711382
-- name    : P2M_Domain_Recursive_RecDecidable__of_triple_zero_one_char_a50339711382
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:03:25.864633+00:00
-- url     : https://prove2.me/theorems/4a09e7e8-6e7a-5d6d-80e7-3e7814f2560d
-- title:
--   P2 M Domain Recursive Rec Decidable  of triple zero one char a50339711382: P2 M Domain Recursive Rec Decidable  of triple zero one char a50339711382
-- statement:
--   **Triple `{0,1}` characteristic.** When the Bool decider has been packaged as a unary
--   primitive-recursive function on `Nat.pair n (Nat.pair m k)`, reindex to `RecDecidable₃`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L404-L410
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L404-L410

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

theorem P2M_Domain_Recursive_RecDecidable__of_triple_zero_one_char_a50339711382 {r : ℕ → ℕ → ℕ → Prop} {f : ℕ → ℕ}
    (hf : Nat.Primrec f) (h01 : ∀ t, f t = 0 ∨ f t = 1)
    (hfe : ∀ n m k, r n m k ↔ f (Nat.pair n (Nat.pair m k)) = 1) :
    RecDecidable₃ r := by sorry

alias «Domain».«Recursive».«RecDecidable₃».«of_triple_zero_one_char» := P2M_Domain_Recursive_RecDecidable__of_triple_zero_one_char_a50339711382
