-- Prove2me | Theorems.hex_4a.hex_be.Thm_Kyprianou_Ch06_Bridges_finiteWalkGridExtremaAttainedV2
-- name    : Kyprianou.Ch06.Bridges.finiteWalkGridExtremaAttainedV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T14:27:23.320131+00:00
-- url     : https://prove2.me/theorems/4abec401-16b9-5c62-9876-636c6216ff5d
-- title:
--   Finite walk grid extrema and complementary epochs are attained
-- statement:
--   The grid is a nonempty finite set of indices. Its height image attains both extrema. The last maximum and first minimum index belong to their respective nonempty finite arg-extremum sets.
-- source:
--   Kyprianou (2006), Theorem 6.16

import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.ConditionallyCompleteLattice.Finset
open Set
set_option autoImplicit false

/-- Both complementary extremum epochs of a finite nonempty walk grid
are actual indices attaining the corresponding height. -/
theorem Kyprianou.Ch06.Bridges.finiteWalkGridExtremaAttainedV2 (f : Nat → Real) (N : Nat) :
    let high := sSup (f '' {n : Nat | n ≤ N})
    let low := sInf (f '' {n : Nat | n ≤ N})
    let G := sSup {n : Nat | n ≤ N ∧ f n = high}
    let D := sInf {n : Nat | n ≤ N ∧ f n = low}
    G ≤ N ∧ f G = high ∧ D ≤ N ∧ f D = low ∧
      (∀ k ≤ N, f k ≤ high ∧ low ≤ f k) := by
  sorry
