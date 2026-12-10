-- Prove2me | Theorems.hex_63.hex_17.Thm_Kozyakin2026_cylinder_of_interior
-- name    : Kozyakin2026.cylinder_of_interior
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:56:31.830861+00:00
-- url     : https://prove2.me/theorems/6317c68f-54ff-587f-8e74-0dde78e965f5
-- title:
--   A set of sequences with an interior point contains a whole prefix cylinder
-- statement:
--   If a set $S$ of sequences (product topology) has nonempty interior, then there are $k\ge1$ and a sequence $x$ such that every sequence agreeing with $x$ in its first $k$ terms lies in $S$.
-- source:
--   V. Kozyakin, The problem of boundedness of matrix products with alternating factors from two sets of matrices revisited, arXiv:2611.40825v1 (2026), proofs of Theorems 1 and 2 (the estimate $\rho\le 2^{-k}\le\varepsilon$)

import Definitions.hex_47.hex_8f.Def_Kozyakin2026_Defs
import Mathlib

namespace Kozyakin2026

theorem cylinder_of_interior {α : Type*} [TopologicalSpace α] (S : Set (ℕ → α))
    (hS : (interior S).Nonempty) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ x : ℕ → α, ∀ a : ℕ → α, (∀ i < k, a i = x i) → a ∈ S := by sorry

end Kozyakin2026
