-- Prove2me | Theorems.hex_a0.hex_68.Thm_P2M_Domain_Recursive_primrec_add__cbf6235daee9
-- name    : P2M_Domain_Recursive_primrec_add__cbf6235daee9
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:50:51.088778+00:00
-- url     : https://prove2.me/theorems/a0684f66-1362-5450-a818-1e96339a919e
-- title:
--   P2 M Domain Recursive primrec add  cbf6235daee9: P2 M Domain Recursive primrec add  cbf6235daee9
-- statement:
--   `fun n => f n + g n` is primitive recursive.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L299-L302
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L299-L302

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

theorem P2M_Domain_Recursive_primrec_add__cbf6235daee9 {f g : ℕ → ℕ} (hf : Nat.Primrec f) (hg : Nat.Primrec g) :
    Nat.Primrec (fun n => f n + g n) := by sorry

alias «Domain».«Recursive».«primrec_add₂» := P2M_Domain_Recursive_primrec_add__cbf6235daee9
