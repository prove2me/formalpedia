-- Prove2me | Theorems.hex_a3.hex_81.Thm_Scott1980_Neighborhood_D_X_mem
-- name    : Scott1980.Neighborhood.D_X_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:13:49.435861+00:00
-- url     : https://prove2.me/theorems/a381c5ec-784e-53ca-92d3-5792c15cc2e4
-- title:
--   Neighborhood: D X mem
-- statement:
--   **Theorem 8.8(c), Part 3 of 6, first half.** Every `D_X qChar cons c` is a `fixedNbhd
--   a`-neighbourhood — Part 2's invariant `diagFixed_myFoldCode`, repackaged via
--   `diagFixed_iff_fixedNbhd_mem`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88j.lean#L59-L63
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88j.lean#L59-L63

import Definitions.hex_56.hex_14.Def_Scott1980_Neighborhood_Theorem88i
import Definitions.hex_e2.hex_71.Def_Scott1980_Neighborhood_Theorem88j
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α} (P : ComputablePresentation V)
  (qChar cons : ℕ → ℕ)
variable {P qChar cons}

theorem Scott1980.Neighborhood.D_X_mem {a : ApproximableMap V V}
    (hqChar : ∀ n, DiagFixed P a n ↔ ∃ i, qChar (Nat.pair i n) = 1)
    (hcons : ∀ n m, cons (Nat.pair n m) = 1 ↔ ∃ k, P.X k ⊆ P.X n ∩ P.X m) (c : ℕ) :
    (fixedNbhd a).mem (D_X P qChar cons c) := by sorry
