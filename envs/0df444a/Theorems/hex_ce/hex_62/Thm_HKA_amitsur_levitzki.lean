-- Prove2me | Theorems.hex_ce.hex_62.Thm_HKA_amitsur_levitzki
-- name    : HKA.amitsur_levitzki
-- status  : Open
-- author  : @LG
-- created : 2026-12-06T11:04:05.43549+00:00
-- url     : https://prove2.me/theorems/ce62f9f7-316a-50c6-b286-b4f3a3172ddb
-- title:
--   The standard polynomial $S_{2n}$ is an identity of $\mathrm{M}_n(K)$ (Amitsur–Levitzki, 1950)
-- statement:
--   **Milestone 1.** For every field $K$ and every $n$, the standard polynomial $S_{2n}$ of degree $2n$ is a polynomial identity of the matrix algebra $\mathrm{M}_n(K)$: substituting arbitrary $n \times n$ matrices for its $2n$ free generators always evaluates to the zero matrix.
--
--   This is the cornerstone of polynomial identity theory and the tool behind the finite-dimensional-to-PI bridge (Milestone 2).
-- source:
--   S. A. Amitsur and J. Levitzki, "Minimal identities for algebras", Proceedings of the American Mathematical Society 1 (1950), 449-463, https://doi.org/10.2307/2032354.

import Mathlib
import Definitions.hex_14.hex_00.Def_HKA_Identities

namespace HKA

/-- For every field $K$ and every $n$, the standard polynomial $S_{2n}$ of degree
$2n$ is a polynomial identity of the matrix algebra $\mathrm{M}_n(K)$. -/
theorem amitsur_levitzki (K : Type) [Field K] (n : ℕ) :
    IsPolynomialIdentity K (Matrix (Fin n) (Fin n) K) (standardPoly K (2 * n)) := by
  sorry

end HKA
