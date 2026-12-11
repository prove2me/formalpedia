-- Prove2me | Theorems.hex_73.hex_d8.Thm_Lee2026_thm51a
-- name    : Lee2026.thm51a
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:38:30.213302+00:00
-- url     : https://prove2.me/theorems/73d8bfb4-9337-57e3-abee-49622bf0e7ec
-- title:
--   Theorem 5.1(a): the endpoint certificate
-- statement:
--   Let $\bar x\in X_0$ with $E\bar x\ge h$, $y\ge0$, $u=\hat u(y)$, and suppose $v(u)=c'\bar x$. Then $\bar x$ minimizes $c'x$ over $\{x\in\operatorname{conv}X_0: Ex\ge h\}$ (so is optimal for $Q$ and $Q_X$, with no duality gap), and $u\ge0$ maximizes $v$ over $\mathbb R^d_+$.
-- source:
--   J. Lee, Projection compensates for an overestimated Polyak target, arXiv:2612.04757v1 (2026), Theorem 5.1(a)

import Definitions.hex_3c.hex_fa.Def_Lee2026_Defs
import Mathlib

namespace Lee2026

open RealInnerProductSpace

theorem thm51a {d n : ℕ} (X0 : Finset (EuclideanSpace ℝ (Fin n))) (hX0 : X0.Nonempty) (c : EuclideanSpace ℝ (Fin n))
    (E : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) (h : EuclideanSpace ℝ (Fin d))
    {xb : EuclideanSpace ℝ (Fin n)} (hxb : xb ∈ X0) (hfeas : Feasible E h xb) {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ orthant d)
    (hval : dualFun X0 hX0 c E h (slackZero (h - E xb) y) = ⟪c, xb⟫) :
    (∀ x ∈ convexHull ℝ (X0 : Set (EuclideanSpace ℝ (Fin n))), Feasible E h x → ⟪c, xb⟫ ≤ ⟪c, x⟫) ∧
    (slackZero (h - E xb) y ∈ orthant d ∧
      ∀ u ∈ orthant d, dualFun X0 hX0 c E h u ≤ dualFun X0 hX0 c E h (slackZero (h - E xb) y)) := by sorry

end Lee2026
