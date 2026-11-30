-- Prove2me | Theorems.hex_7d.hex_85.Thm_Scott1980_Neighborhood_D_X_cons_iff
-- name    : Scott1980.Neighborhood.D_X_cons_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:14:57.491613+00:00
-- url     : https://prove2.me/theorems/7d8556bd-b900-466b-bb46-2abc1176c27d
-- title:
--   Neighborhood: D X cons iff
-- statement:
--   **The one genuine lemma of Theorem 8.8(c), Part 4 of 6.** `D`-consistency of two list-codes
--   (`∃ k, D_X k ⊆ D_X c₁ ∩ D_X c₂`) is equivalent to plain `V`-consistency of the underlying raw
--   `myFoldCode` indices.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88k.lean#L60-L85
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88k.lean#L60-L85

import Definitions.hex_e2.hex_71.Def_Scott1980_Neighborhood_Theorem88j
import Definitions.hex_ad.hex_77.Def_Scott1980_Neighborhood_Theorem88k
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α} (P : ComputablePresentation V)
  (qChar cons : ℕ → ℕ)
variable {P qChar cons}

theorem Scott1980.Neighborhood.D_X_cons_iff {a : ApproximableMap V V}
    (hqChar : ∀ n, DiagFixed P a n ↔ ∃ i, qChar (Nat.pair i n) = 1)
    (hcons : ∀ n m, cons (Nat.pair n m) = 1 ↔ ∃ k, P.X k ⊆ P.X n ∩ P.X m) (c₁ c₂ : ℕ) :
    (∃ k, D_X P qChar cons k ⊆ D_X P qChar cons c₁ ∩ D_X P qChar cons c₂) ↔
      (∃ k, P.X k ⊆ P.X (myFoldCode P qChar cons c₁) ∩ P.X (myFoldCode P qChar cons c₂)) := by sorry
