-- Prove2me | Theorems.hex_69.hex_29.Thm_Scott1980_Neighborhood_myFold_diagFixed_of_diagFixed
-- name    : Scott1980.Neighborhood.myFold_diagFixed_of_diagFixed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:13:40.055445+00:00
-- url     : https://prove2.me/theorems/6929ea6b-55d2-5bda-8ef5-f5afacde5195
-- title:
--   Neighborhood: my Fold diag Fixed of diag Fixed
-- statement:
--   **The fold invariant, over an arbitrary starting accumulator.**
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88i.lean#L119-L128
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88i.lean#L119-L128

import Definitions.hex_82.hex_45.Def_Scott1980_Neighborhood_Theorem88h
import Definitions.hex_56.hex_14.Def_Scott1980_Neighborhood_Theorem88i
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α} (P : ComputablePresentation V)
  (qChar cons : ℕ → ℕ)
variable {P qChar cons}

theorem Scott1980.Neighborhood.myFold_diagFixed_of_diagFixed {a : ApproximableMap V V}
    (hqChar : ∀ n, DiagFixed P a n ↔ ∃ i, qChar (Nat.pair i n) = 1)
    (hcons : ∀ n m, cons (Nat.pair n m) = 1 ↔ ∃ k, P.X k ⊆ P.X n ∩ P.X m) (l : List ℕ) :
    ∀ {r : ℕ}, DiagFixed P a r → DiagFixed P a (l.foldl (myStep P qChar cons) r) := by sorry
