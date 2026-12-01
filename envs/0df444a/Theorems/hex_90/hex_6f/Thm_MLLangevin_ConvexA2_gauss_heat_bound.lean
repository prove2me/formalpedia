-- Prove2me | Theorems.hex_90.hex_6f.Thm_MLLangevin_ConvexA2_gauss_heat_bound
-- name    : MLLangevin.ConvexA2.gauss_heat_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T02:20:52.05424+00:00
-- url     : https://prove2.me/theorems/906f9cd0-53de-5e15-84b3-985c5a321dc1
-- title:
--   Gaussian heat bound $|\mathbb E\,b(z+c\xi)-b(z)|\le \frac{c^2s}{2}\|\Delta b\|_{2,\infty}$
-- statement:
--   Gaussian heat-semigroup bound for a $\mathcal C^2$ drift with bounded derivatives.
--
--   Let $b:\mathbb R^d\to\mathbb R^d$ be of class $\mathcal C^2$ with bounded first and second derivatives, and write
--   $$\|\Delta b\|_{2,\infty} = \sup_{x\in\mathbb R^d} |\Delta b(x)|,\qquad \Delta b = (\Delta b_1,\dots,\Delta b_d),\quad \Delta b_i = \sum_{j=1}^d \partial^2_{x_j} b_i .$$
--   Let $s\ge0$ and let $\xi\sim\mathcal N(0,sI_d)$. Then for every $z\in\mathbb R^d$ and $c\in\mathbb R$,
--   $$\bigl|\,\mathbb E\, b(z+c\,\xi) - b(z)\,\bigr| \;\le\; \frac{c^2 s}{2}\,\|\Delta b\|_{2,\infty}.$$
--
--   This is the discrete counterpart of the second-order expansion $\mathbb E\,b(z+\sigma W_u) - b(z) = \frac{\sigma^2}{2}\int_0^u \mathbb E\,\Delta b(z+\sigma W_v)\,dv$ used in the source to control the term involving $\Delta b$ in the confluence estimate (H2) with $\mathfrak a = 2$; it is the only place where second derivatives of $b$ enter.
--
--   **Formalization Note** $\mathcal N(0,sI_d)$ is `gaussInc d s`, and $\|\Delta b\|_{2,\infty}^2$ is `lapNormSq b` (a supremum of $|\Delta b(x)|^2$), so the right-hand side uses its square root.
-- source:
--   Egéa–Panloup, Multilevel-Langevin pathwise average for Gibbs approximation, arXiv:2109.07753v2, Section 5.2 (proof of Proposition 5.1 (ii), p. 32–33: bound of the Δb term via Itô/heat expansion, ‖Δb‖_{2,∞} as in (18))

import Mathlib
import Definitions.hex_9f.hex_cb.Def_MLLangevin_ConvexA2_Canonical
import Definitions.hex_cb.hex_39.Def_MLLangevin_ConvexA2_DriftNorms

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open EthierKurtz

namespace MLLangevin.ConvexA2

theorem gauss_heat_bound {d : ℕ} {b : SDEState d → SDEState d} (hb : C2Bounded b) (s : ℝ)
    (hs : 0 ≤ s) (c : ℝ) (z : SDEState d) :
    ‖∫ ξ, b (z + c • ξ) ∂gaussInc d s - b z‖ ≤ c ^ 2 * s / 2 * Real.sqrt (lapNormSq b) := by sorry

end MLLangevin.ConvexA2
