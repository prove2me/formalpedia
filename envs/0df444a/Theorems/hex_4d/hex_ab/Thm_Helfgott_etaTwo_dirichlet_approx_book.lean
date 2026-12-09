-- Prove2me | Theorems.hex_4d.hex_ab.Thm_Helfgott_etaTwo_dirichlet_approx_book
-- name    : Helfgott.etaTwo_dirichlet_approx_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-09T01:27:53.87729+00:00
-- url     : https://prove2.me/theorems/4dab3e7e-50cc-5320-a0d7-19df3404fa9c
-- title:
--   Dirichlet approximation on the circle: $2\alpha=a/q+\delta/z$ with $q\le Q$, $|\delta|/z\le 1/(qQ)$
-- statement:
--   ## Dirichlet approximation of $2\alpha$ at scale $z$
--
--   Let $z>0$ and $Q\ge1$, and let $\alpha\in\mathbb R/\mathbb Z$. Then there exist $\delta\in\mathbb R$, $a\in\mathbb Z$ and $q\in\mathbb N$ with
--   $$1\le q,\qquad (a,q)=1,\qquad q\le Q,\qquad \frac{|\delta|}{z}\le\frac{1}{qQ},$$
--   and
--   $$2\alpha\equiv \frac aq+\frac{\delta}{z}\pmod 1.$$
--
--   This is Dirichlet's approximation theorem in the normalisation used by Theorem 3.1.1: the displacement $|\delta|\le z/(qQ)=O(z^{1/3})$ after choosing $Q=\tfrac34 z^{2/3}$.
--
--   **Role.** Produces the rational approximation consumed by the first/second cases of Theorem 3.1.1 and by the off-arc denominator argument.
--
--   Source: `calr3/ternary-goldbach`, `TernaryGoldbach/MinorArcs/SecondChoice.lean` theorem `exists_approx2` (Dirichlet, transported from the real line to the circle).
-- source:
--   calr3/ternary-goldbach, TernaryGoldbach/MinorArcs/SecondChoice.lean exists_approx2 (AddCircle transport)

import Mathlib
open MeasureTheory
open Real
open scoped BigOperators Classical

namespace Helfgott

theorem etaTwo_dirichlet_approx_book (z : ℝ) (hz : 0 < z) (Q : ℝ) (hQ : 1 ≤ Q)
    (α : AddCircle (1 : ℝ)) :
    ∃ (δ : ℝ) (a : ℤ) (q : ℕ),
      1 ≤ q ∧ IsCoprime a (q : ℤ) ∧ (q : ℝ) ≤ Q ∧
        |δ / z| ≤ 1 / ((q : ℝ) * Q) ∧
        α + α = (((a : ℝ) / (q : ℝ) + δ / z : ℝ) : AddCircle (1 : ℝ)) := by sorry

end Helfgott
