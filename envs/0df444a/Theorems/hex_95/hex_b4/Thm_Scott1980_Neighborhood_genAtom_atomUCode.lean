-- Prove2me | Theorems.hex_95.hex_b4.Thm_Scott1980_Neighborhood_genAtom_atomUCode
-- name    : Scott1980.Neighborhood.genAtom_atomUCode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:06:07.856919+00:00
-- url     : https://prove2.me/theorems/95b42f3a-aa23-4db0-9b02-31348ec6a5cf
-- title:
--   Neighborhood: gen Atom atom UCode
-- statement:
--   **Per-step `D`-side correctness.** The accumulated `(pos, neg)` code pair at depth `n`, for
--   bit-source `k`, tracks exactly the same atom as `genAtom (idxSet (e P)) Set.univ (deltaOf k) n`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L392-L419
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L392-L419

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.genAtom_atomUCode (k : ℕ) :
    ∀ n, genAtom (idxSet (e P)) Set.univ (deltaOf k) n
      = DAtom (P0 P) (decodeList (atomUPos P n k)) (decodeList (atomUNeg P n k)) := by sorry
