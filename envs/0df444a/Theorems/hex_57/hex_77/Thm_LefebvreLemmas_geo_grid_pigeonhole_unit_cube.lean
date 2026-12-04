-- Prove2me | Theorems.hex_57.hex_77.Thm_LefebvreLemmas_geo_grid_pigeonhole_unit_cube
-- name    : LefebvreLemmas.geo_grid_pigeonhole_unit_cube
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:36:09.614846+00:00
-- url     : https://prove2.me/theorems/5777f003-c3ca-5d4f-977a-b346cd7b0cf6
-- title:
--   Grid pigeonhole unit cube
-- statement:
--   Let $n\ge1$, $d\ge0$ and $p_1,\dots,p_{n^d+1}\in[0,1]^d$. Then there exist $i\ne j$ with
--   $$\|p_i-p_j\|_\infty=\max_k |p_{i,k}-p_{j,k}|\le\frac1n .$$
--   (Pigeonhole on the $n^d$ sub-cubes of side $1/n$.)
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original formalization; folklore (Dirichlet's box principle on a grid of sub-cubes).

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas

/-- Among any `n^d + 1` points of the unit cube `[0, 1]^d` (`n ≥ 1`), two with distinct indices differ by at most `1/n` in every coordinate. -/
theorem geo_grid_pigeonhole_unit_cube (n d : ℕ) (hn : 0 < n) (p : Fin (n ^ d + 1) → Fin d → ℝ)
    (hp : ∀ i k, 0 ≤ p i k ∧ p i k ≤ 1) :
    ∃ i j, i ≠ j ∧ ∀ k, |p i k - p j k| ≤ 1 / n := by
  sorry

end LefebvreLemmas
