-- Prove2me | Theorems.hex_8d.hex_97.Thm_Scott1980_Neighborhood_primrec_diffCode
-- name    : Scott1980.Neighborhood.primrec_diffCode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:15:18.573667+00:00
-- url     : https://prove2.me/theorems/8d97a996-4a69-5734-89ee-ad7eba30ef64
-- title:
--   Neighborhood: primrec diff Code
-- statement:
--   The Neighborhood construction uses the primrec diff Code property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L340-L346
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L340-L346

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_ee.hex_91.Def_Scott1980_Neighborhood_IntervalPrimrec
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.primrec_diffCode : Nat.Primrec (fun t : ℕ => diffCode t.unpair.1 t.unpair.2) := by sorry
