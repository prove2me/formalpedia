-- Prove2me | Theorems.hex_56.hex_8c.Thm_Scott1980_Neighborhood_atomUCode_inter_succ_empty_of_junk
-- name    : Scott1980.Neighborhood.atomUCode_inter_succ_empty_of_junk
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:06:55.02674+00:00
-- url     : https://prove2.me/theorems/568c1c86-dc7e-4a4b-b895-545dcd8bb600
-- title:
--   Neighborhood: atom UCode inter succ empty of junk
-- statement:
--   **The junction lemma**: once a bit-source's atom is still non-empty at depth `n` but becomes
--   junk at depth `n + 1`, `genAtom`'s corresponding step (against `Yc P`/`U.master`) is already
--   empty. Two cases on `deltaOf k n`: `true` reduces directly to
--   `atomUCode_disjoint_YseqCode_of_posTwin_empty` (`k` already *is* its own positive twin); `false`
--   needs the extra fact that the depth-`n` atom's own code is *unchanged* by its positive twin (since
--   the "negative refinement" being `D`-side empty forces the whole atom into the positive side,
--   `DAtom_union`), so `atomUCode_succ_true` at the twin identifies `atomUCode P n k` with the
--   intersection against `YseqCode`'s union outright, i.e. `UX (atomUCode P n k) ⊆ Yc P n`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L1239-L1309
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L1239-L1309

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.atomUCode_inter_succ_empty_of_junk {n k : ℕ} (hn0 : atomUEmpty P n k = 0)
    (hjunk : atomUEmpty P (n + 1) k = 1) :
    UX (atomUCode P n k) ∩ (if deltaOf k n then Yc P n else U.master \ Yc P n) = ∅ := by sorry
