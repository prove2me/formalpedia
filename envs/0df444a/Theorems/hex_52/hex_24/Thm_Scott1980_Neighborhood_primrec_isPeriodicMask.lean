-- Prove2me | Theorems.hex_52.hex_24.Thm_Scott1980_Neighborhood_primrec_isPeriodicMask
-- name    : Scott1980.Neighborhood.primrec_isPeriodicMask
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:26:59.308622+00:00
-- url     : https://prove2.me/theorems/52242f0c-a000-5922-837c-0e54ca618fe9
-- title:
--   Neighborhood: primrec is Periodic Mask
-- statement:
--   The Neighborhood construction uses the primrec is Periodic Mask property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/MinLevel.lean#L71-L90
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/MinLevel.lean#L71-L90

import Definitions.hex_c4.hex_58.Def_Scott1980_Neighborhood_LevelSetPrimrec
import Definitions.hex_c6.hex_38.Def_Scott1980_Neighborhood_MinLevel
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.primrec_isPeriodicMask :
    Nat.Primrec (fun t => isPeriodicMask t.unpair.1 t.unpair.2.unpair.1 t.unpair.2.unpair.2) := by sorry
