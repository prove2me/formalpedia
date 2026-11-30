-- Prove2me | Theorems.hex_b7.hex_dd.Thm_P2M_Domain_Recursive_RecDecidable__of_paired_zero_one_char_59c0bca6a0ac
-- name    : P2M_Domain_Recursive_RecDecidable__of_paired_zero_one_char_59c0bca6a0ac
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:54:16.985132+00:00
-- url     : https://prove2.me/theorems/b7dd1b71-480d-5015-bb09-1eac59c29f18
-- title:
--   P2 M Domain Recursive Rec Decidable  of paired zero one char 59c0bca6a0ac: P2 M Domain Recursive Rec Decidable  of paired zero one char 59c0bca6a0ac
-- statement:
--   **Paired `{0,1}` characteristic.** When the Bool decider has been packaged as a unary
--   primitive-recursive function on `Nat.pair n m`, reindex to `RecDecidable₂`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L395-L400
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L395-L400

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

theorem P2M_Domain_Recursive_RecDecidable__of_paired_zero_one_char_59c0bca6a0ac {r : ℕ → ℕ → Prop} {f : ℕ → ℕ} (hf : Nat.Primrec f)
    (h01 : ∀ t, f t = 0 ∨ f t = 1) (hfe : ∀ n m, r n m ↔ f (Nat.pair n m) = 1) :
    RecDecidable₂ r := by sorry

alias «Domain».«Recursive».«RecDecidable₂».«of_paired_zero_one_char» := P2M_Domain_Recursive_RecDecidable__of_paired_zero_one_char_59c0bca6a0ac
