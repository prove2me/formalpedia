-- Prove2me | Theorems.hex_75.hex_30.Thm_Scott1980_Neighborhood_atomUCode_eq_genAtomYseqCode
-- name    : Scott1980.Neighborhood.atomUCode_eq_genAtomYseqCode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:05:58.78495+00:00
-- url     : https://prove2.me/theorems/7530ef5e-237b-5284-977d-773c65547cc0
-- title:
--   Neighborhood: atom UCode eq gen Atom Yseq Code
-- statement:
--   **The closed-form correspondence** (mirrors `Theorem88.lean`'s `atomU_eq_genAtom`): whenever
--   `k`'s bit-source is still `D`-side non-empty at depth `n`, the `U`-code `atomUCode P n k` is
--   *exactly* the generic atom built from `Yc P`/`U.master` — proved by induction, using
--   `atomUCode_succ_true`/`atomUCode_succ_false` to match `genAtom`'s own recursive step verbatim.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L1199-L1229
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L1199-L1229

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.atomUCode_eq_genAtomYseqCode (k : ℕ) :
    ∀ n, atomUEmpty P n k = 0 → UX (atomUCode P n k) = genAtom (Yc P) U.master (deltaOf k) n := by sorry
