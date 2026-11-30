-- Prove2me | Theorems.hex_c7.hex_f2.Thm_Domain_Recursive_primrec_isBinDigit
-- name    : Domain.Recursive.primrec_isBinDigit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:58:22.885754+00:00
-- url     : https://prove2.me/theorems/c7f2a282-e4ea-5208-901e-155f7e94c8d1
-- title:
--   Recursive: primrec is Bin Digit
-- statement:
--   The Recursive construction uses the primrec is Bin Digit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L1777-L1781
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L1777-L1781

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

theorem Domain.Recursive.primrec_isBinDigit : Nat.Primrec isBinDigit := by sorry
