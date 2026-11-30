-- Prove2me | Theorems.hex_59.hex_e2.Thm_Scott1980_Neighborhood_primrec_clipLtListCode
-- name    : Scott1980.Neighborhood.primrec_clipLtListCode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:53:56.432286+00:00
-- url     : https://prove2.me/theorems/59e2b296-bb73-5dc3-b005-ef48e5eefc50
-- title:
--   Neighborhood: primrec clip Lt List Code
-- statement:
--   The Neighborhood construction uses the primrec clip Lt List Code property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitU.lean#L118-L121
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitU.lean#L118-L121

import Definitions.hex_9a.hex_88.Def_Scott1980_Neighborhood_UComputablePresentation
import Definitions.hex_bf.hex_1c.Def_Scott1980_Neighborhood_SplitU
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive NeighborhoodSystem

theorem Scott1980.Neighborhood.primrec_clipLtListCode : Nat.Primrec (fun t : ℕ => clipLtListCode t.unpair.1 t.unpair.2) := by sorry
