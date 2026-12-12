-- Prove2me | Theorems.hex_c7.hex_5c.Thm_GaussianCubicFibers_exact_initial_counts
-- name    : GaussianCubicFibers.exact_initial_counts
-- status  : Proved
-- author  : @studer
-- created : 2026-12-12T13:14:24.981276+00:00
-- url     : https://prove2.me/theorems/c75c5cd2-e746-5ff8-b348-760db4365f15
-- title:
--   Exact initial pullback counts for a critical-fixed cubic
-- statement:
--   Let $K$ be a finite field of characteristic different from $2$ and $3$, with an element $i$ satisfying $i^2=-1$. Put $f(x)=(x^3+3x)/2$. Let $R_k$ count the field elements satisfying $(f^k(x))^2=-1$, and let $c$ count the roots of $u^3-3u-4$ in $K$.
--
--   Then $R_0=2$, $R_1=4$, and $R_2=4+2c$ with $c\in\{0,3\}$. If $c=0$, then $R_k=4$ for every $k\ge1$. Here $f^k$ denotes iteration, and the root counts are counts of distinct field elements.
-- source:
--   Lean handoff D3, A critical-fixed Gaussian cubic, exact first fibers. Auxiliary cubic dichotomy proved via the quadratic quotient's discriminant.

import Mathlib
open scoped Classical

theorem GaussianCubicFibers.exact_initial_counts {K : Type*} [Field K] [Fintype K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (i : K) (hi : i ^ 2 = -1) :
    let f : K → K := fun x => (x ^ 3 + 3 * x) / 2
    let R : ℕ → ℕ := fun k => (Finset.univ.filter (fun x : K => (f^[k] x) ^ 2 = -1)).card
    let c := (Finset.univ.filter (fun x : K => x ^ 3 - 3 * x - 4 = 0)).card
    R 0 = 2 ∧ R 1 = 4 ∧ R 2 = 4 + 2 * c ∧ (c = 0 ∨ c = 3) ∧
      (c = 0 → ∀ k : ℕ, R (k + 1) = 4) := by sorry
