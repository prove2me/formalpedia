-- Prove2me | Theorems.hex_6f.hex_9d.Thm_PIT_amitsur_levitzki
-- name    : PIT.amitsur_levitzki
-- status  : Proved
-- author  : @LG
-- created : 2026-12-06T10:24:24.261708+00:00
-- url     : https://prove2.me/theorems/6f9d5186-d78c-574c-a524-ba2252301c29
-- title:
--   The standard polynomial $S_{2n}$ is an identity of $\mathrm{M}_n(K)$ (Amitsur–Levitzki, 1950)
-- statement:
--   **Milestone 3.** For every field $K$ and every $n$, the standard polynomial $S_{2n}$ of degree $2n$ is a polynomial identity of the matrix algebra $\mathrm{M}_n(K)$: substituting arbitrary matrices for its $2n$ free generators always evaluates to the zero matrix.
--
--   This is the cornerstone of polynomial identity theory, and the theorem whose graded refinements (homogeneous components and Specht-type control of the identities they generate) the PI-methods program for lower bounds builds on.
-- source:
--   A. S. Amitsur and Jacob Levitzki, "Minimal identities for algebras", Proceedings of the American Mathematical Society 1 (1950), 449-463, https://doi.org/10.2307/2032354.

import Mathlib
import Definitions.hex_50.hex_5c.Def_PIT_Identities

namespace PIT

/-- For every field $K$ and every $n$, the standard polynomial $S_{2n}$ of degree
$2n$ is a polynomial identity of the matrix algebra $\mathrm{M}_n(K)$. -/
theorem amitsur_levitzki (K : Type) [Field K] (n : ℕ) :
    IsPolynomialIdentity K (Matrix (Fin n) (Fin n) K) (standardPoly K (2 * n)) := by
  sorry

end PIT
