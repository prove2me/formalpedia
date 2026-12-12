-- Prove2me | Theorems.hex_94.hex_17.Thm_QuarticPhaseLimit_five_point_obstruction
-- name    : QuarticPhaseLimit.five_point_obstruction
-- status  : Proved
-- author  : @studer
-- created : 2026-12-12T10:35:15.478714+00:00
-- url     : https://prove2.me/theorems/94179d06-2d58-52f4-83dd-57af634d14c5
-- title:
--   A five-point obstruction to approximating a quartic phase by a cubic
-- statement:
--   Let $f$ be a real quartic polynomial with leading coefficient $w$, and let $g$ be any real polynomial of degree at most three. Let $x,h\in\mathbb R$ and consider the five points $x+jh$ for $j=0,\dots,4$. Suppose
--   $$
--   16\varepsilon<24wh^4<1-16\varepsilon .
--   $$
--   Then the five values $f(x+jh)-g(x+jh)$ cannot all lie within $\varepsilon$ of integers. Lean writes the difference as $wt^4-(At^3+Bt^2+Ct+D)$.
--
--   This is the five-point obstruction from the note *A finite-difference limit on local quartic-wave compression*, item L2 of the Lean handoff. The underlying difference identity is classical. [Finite differences of a polynomial](https://fractal.math.unr.edu/~ejolson/466-20/finite.pdf#page=1)
-- source:
--   A finite-difference limit on local quartic-wave compression, Exact theorem (Lean handoff L2). Classical difference identity: Erik Olson, Finite Differences of a Polynomial, p. 1, https://fractal.math.unr.edu/~ejolson/466-20/finite.pdf#page=1

import Mathlib

theorem QuarticPhaseLimit.five_point_obstruction (w A B C D x h ε : ℝ)
    (hlo : 16 * ε < 24 * w * h ^ 4)
    (hhi : 24 * w * h ^ 4 < 1 - 16 * ε) :
    ¬ ∀ j : Fin 5, ∃ k : ℤ,
      |w * (x + (j.val : ℝ) * h) ^ 4 -
        (A * (x + (j.val : ℝ) * h) ^ 3 + B * (x + (j.val : ℝ) * h) ^ 2 +
          C * (x + (j.val : ℝ) * h) + D) - k| ≤ ε := by sorry
