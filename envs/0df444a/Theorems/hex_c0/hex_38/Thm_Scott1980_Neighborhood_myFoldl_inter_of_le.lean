-- Prove2me | Theorems.hex_c0.hex_38.Thm_Scott1980_Neighborhood_myFoldl_inter_of_le
-- name    : Scott1980.Neighborhood.myFoldl_inter_of_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:14:13.773363+00:00
-- url     : https://prove2.me/theorems/c038e431-b5e4-5fb7-ae4a-6757483075eb
-- title:
--   Neighborhood: my Foldl inter of le
-- statement:
--   **The key lemma.** Refolding a list `l` from a start `n` that is `⊆` (in `P.X`) another start
--   `r`, reproduces `P.X n ∩ P.X (fold of l from r)` — *provided* this is already known to be
--   `V`-consistent at the end (i.e. `∃ k, P.X k ⊆ P.X n ∩ P.X (l.foldl … r)`). No `a`/`DiagFixed`
--   apparatus is needed: this is a purely structural fact about `myStep`'s consistency gate.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88l.lean#L95-L161
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88l.lean#L95-L161

import Definitions.hex_ad.hex_77.Def_Scott1980_Neighborhood_Theorem88k
import Definitions.hex_24.hex_64.Def_Scott1980_Neighborhood_Theorem88l
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α} (P : ComputablePresentation V)
  (qChar cons : ℕ → ℕ)
variable {P qChar cons}

theorem Scott1980.Neighborhood.myFoldl_inter_of_le
    (hcons : ∀ n m, cons (Nat.pair n m) = 1 ↔ ∃ k, P.X k ⊆ P.X n ∩ P.X m) :
    ∀ (l : List ℕ) {n r : ℕ}, P.X n ⊆ P.X r →
      (∃ k, P.X k ⊆ P.X n ∩ P.X (l.foldl (myStep P qChar cons) r)) →
      P.X (l.foldl (myStep P qChar cons) n) = P.X n ∩ P.X (l.foldl (myStep P qChar cons) r) := by sorry
