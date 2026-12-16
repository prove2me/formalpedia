-- Prove2me | Theorems.hex_a1.hex_84.Thm_RadoSquare_threshold
-- name    : RadoSquare.threshold
-- status  : Proved
-- author  : @queelius
-- created : 2026-12-16T01:57:48.318724+00:00
-- url     : https://prove2.me/theorems/a1845cf0-7bec-5281-b029-1c2ea055f3a7
-- title:
--   The perfect-square law for the distinct-variable Rado numbers of x + by = bz
-- statement:
--   Let $b$ be an integer at least $4$. Among the positive integers $n$, the least one such that every two-coloring of $\{1,\ldots,n\}$ has a monochromatic solution of $x+by=bz$ with $x,y,z$ pairwise distinct is exactly $b^2$.
--
--   The statement includes existence at $b^2$ and minimality among all positive $n$. Colorings in Lean are functions on all natural numbers, restricted here to the given interval. The two colors need not both occur. This formalizes [Alexander Richard Towell, v3, Corollary 19](https://doi.org/10.5281/zenodo.20636185), p. 12, with substantial OpenAI Codex assistance.
-- source:
--   Alexander Richard Towell, The Perfect Square Law for Distinct-Variable Rado Numbers, v3, Definition 1 (p. 3), Theorem 18 and Corollary 19 (pp. 11–12), https://doi.org/10.5281/zenodo.20636185 (CC BY 4.0). Lean formalization with OpenAI Codex assistance.

import Mathlib

theorem RadoSquare.threshold (b : ℕ) (hb : 4 ≤ b) :
    IsLeast {n : ℕ | 1 ≤ n ∧ ∀ c : ℕ → Bool, ∃ x y z : ℕ,
      x ∈ Set.Icc 1 n ∧ y ∈ Set.Icc 1 n ∧ z ∈ Set.Icc 1 n ∧
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ x + b * y = b * z ∧
      c x = c y ∧ c y = c z} (b ^ 2) := by sorry
