-- Prove2me | Theorems.hex_ae.hex_ef.Thm_Domain_Recursive_primrec_isOne
-- name    : Domain.Recursive.primrec_isOne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:50:51.719153+00:00
-- url     : https://prove2.me/theorems/aeeffcfb-12de-553f-b878-0190b391da89
-- title:
--   Recursive: primrec is One
-- statement:
--   The Recursive construction uses the primrec is One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L921-L924
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L921-L924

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

theorem Domain.Recursive.primrec_isOne : Nat.Primrec isOne := by sorry
