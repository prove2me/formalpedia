-- Prove2me | Theorems.hex_75.hex_41.Thm_Scott1980_Neighborhood_myFold_cons
-- name    : Scott1980.Neighborhood.myFold_cons
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:45:49.026011+00:00
-- url     : https://prove2.me/theorems/7541592f-080b-46f2-8120-a0be838717c8
-- title:
--   Neighborhood: my Fold cons
-- statement:
--   The Neighborhood construction uses the my Fold cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88i.lean#L75-L77
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88i.lean#L75-L77

import Definitions.hex_82.hex_45.Def_Scott1980_Neighborhood_Theorem88h
import Definitions.hex_56.hex_14.Def_Scott1980_Neighborhood_Theorem88i
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α} (P : ComputablePresentation V)
  (qChar cons : ℕ → ℕ)

theorem Scott1980.Neighborhood.myFold_cons (e : ℕ) (rest : List ℕ) :
    myFold P qChar cons (e :: rest) = rest.foldl (myStep P qChar cons) (myStep P qChar cons P.masterIdx e) := by sorry
