-- Prove2me | Theorems.hex_cb.hex_ec.Thm_Scott1980_Neighborhood_myFold_diagFixed
-- name    : Scott1980.Neighborhood.myFold_diagFixed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:13:40.450281+00:00
-- url     : https://prove2.me/theorems/cbecc991-901e-5191-b2be-069d9ff2207f
-- title:
--   Neighborhood: my Fold diag Fixed
-- statement:
--   **Correctness of the `qChar`-gated fold, instantiated at the real starting point
--   `P.masterIdx`.**
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88i.lean#L132-L136
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88i.lean#L132-L136

import Definitions.hex_82.hex_45.Def_Scott1980_Neighborhood_Theorem88h
import Definitions.hex_56.hex_14.Def_Scott1980_Neighborhood_Theorem88i
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α} (P : ComputablePresentation V)
  (qChar cons : ℕ → ℕ)
variable {P qChar cons}

theorem Scott1980.Neighborhood.myFold_diagFixed {a : ApproximableMap V V}
    (hqChar : ∀ n, DiagFixed P a n ↔ ∃ i, qChar (Nat.pair i n) = 1)
    (hcons : ∀ n m, cons (Nat.pair n m) = 1 ↔ ∃ k, P.X k ⊆ P.X n ∩ P.X m) (l : List ℕ) :
    DiagFixed P a (myFold P qChar cons l) := by sorry
