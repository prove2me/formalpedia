-- Prove2me | Theorems.hex_af.hex_1e.Thm_Pankov2026_theorem1
-- name    : Pankov2026.theorem1
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T22:27:58.973262+00:00
-- url     : https://prove2.me/theorems/af1ed793-930c-5c14-8308-b9c43c178c28
-- title:
--   Theorem 1: Hadamard designs from a simplex code with a hyperplane replaced
-- statement:
--   For every k >= 4 there are k-dimensional binary simplex codes S != S' in F_2^(2^k - 1), a hyperplane H of S and a hyperplane X of S' with S intersect X = 0, (S \ H) and (X \ {0}) disjoint, and a symmetric (2^k - 1, 2^(k-1), 2^(k-2)) design on {1, ..., 2^k - 1} whose block vectors are exactly (S \ H) union (X \ {0}).
-- source:
--   M. Pankov, Hadamard designs obtained from binary simplex codes by hyperplane replacement, arXiv:2612.19707 (2026), Theorem 1

import Definitions.hex_52.hex_49.Def_Pankov2026_Defs
import Mathlib

namespace Pankov2026


theorem theorem1 (k : ℕ) (hk : 4 ≤ k) :
    ∃ (S S' H X : Submodule (ZMod 2) (Fin (2 ^ k - 1) → ZMod 2))
      (B : Finset (Finset (Fin (2 ^ k - 1)))),
      IsSimplexCode k S ∧ IsSimplexCode k S' ∧ S ≠ S' ∧
      IsHyperplaneOf H S ∧ IsHyperplaneOf X S' ∧ S ⊓ X = ⊥ ∧
      Disjoint ((S : Set (Fin (2 ^ k - 1) → ZMod 2)) \ H) ((X : Set (Fin (2 ^ k - 1) → ZMod 2)) \ {0}) ∧
      IsSymmetricDesign Finset.univ B (2 ^ k - 1) (2 ^ (k - 1)) (2 ^ (k - 2)) ∧
      ∀ x, x ∈ ((S : Set (Fin (2 ^ k - 1) → ZMod 2)) \ H) ∪ ((X : Set (Fin (2 ^ k - 1) → ZMod 2)) \ {0}) ↔
        ∃ b ∈ B, indVec b = x := by
  sorry

end Pankov2026
