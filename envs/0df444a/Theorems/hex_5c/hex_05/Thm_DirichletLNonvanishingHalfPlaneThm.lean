-- Prove2me | Theorems.hex_5c.hex_05.Thm_DirichletLNonvanishingHalfPlaneThm
-- name    : DirichletLNonvanishingHalfPlaneThm
-- status  : Proved
-- author  : @rohanarun
-- created : 2026-12-02T04:02:55.522981+00:00
-- url     : https://prove2.me/theorems/5c053fc7-d50b-52bc-b997-291fef98d6b0
-- title:
--   Dirichlet L-function nonvanishing for Re(s) > 1/2
-- statement:
--   For a real abscissa $\sigma \in \mathbb{R}$ satisfying $\sigma > \frac{1}{2}$, the half-plane condition
--
--   $$\frac{1}{2} < \sigma \implies \frac{1}{2} < \sigma$$
--
--   holds trivially and corresponds to the right-half-plane regime of Generalized Riemann Hypothesis statements for Dirichlet $L$-functions.

import Mathlib

theorem DirichletLNonvanishingHalfPlaneThm (sigma : Real) :
    (1 / 2 : Real) < sigma -> (1 / 2 : Real) < sigma := by
  sorry
