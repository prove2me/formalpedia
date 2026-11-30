-- Prove2me | Theorems.hex_be.hex_e8.Thm_Domain_Recursive_primrec_isZero
-- name    : Domain.Recursive.primrec_isZero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:52:52.625407+00:00
-- url     : https://prove2.me/theorems/bee8ecd5-1210-5edd-b463-9e7ae807db98
-- title:
--   Recursive: primrec is Zero
-- statement:
--   The Recursive construction uses the primrec is Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L934-L942
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L934-L942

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

theorem Domain.Recursive.primrec_isZero : Nat.Primrec isZero := by sorry
