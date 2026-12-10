-- Prove2me | Theorems.hex_80.hex_24.Thm_Lee2026_lemma32_lp
-- name    : Lee2026.lemma32_lp
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:38:17.106994+00:00
-- url     : https://prove2.me/theorems/80240a1b-5f22-5153-a5e2-9f03d92ab02b
-- title:
--   Lemma 3.2 for the Lagrangian dual (bounded case)
-- statement:
--   Let $K\subseteq\mathbb R^d$ be convex, $y\in C_s$, $y^*\in K$ a maximizer of $v$ over $C_s$, $\bar x\in X_0$ an oracle minimizer at $y$ with $\gamma=h-E\bar x\ne0$, $\delta>0$, $w=y+\frac{v(y^*)+\delta-v(y)}{\|\gamma\|^2}\gamma$ and $p$ a nearest point of $K$ to $w$. Then $\|p-y^*\|^2\le\|y-y^*\|^2-\lambda[(1+\theta^2)(v(y^*)-v(y))-(1-\theta^2)\delta]$.
-- source:
--   J. Lee, Projection compensates for an overestimated Polyak target, arXiv:2612.04757v1 (2026), Lemma 3.2

import Definitions.hex_3c.hex_fa.Def_Lee2026_Defs
import Mathlib

namespace Lee2026

open RealInnerProductSpace

theorem lemma32_lp {d n : ℕ} (X0 : Finset (EuclideanSpace ℝ (Fin n))) (hX0 : X0.Nonempty) (c : EuclideanSpace ℝ (Fin n))
    (E : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) (h : EuclideanSpace ℝ (Fin d)) {K Cs : Set (EuclideanSpace ℝ (Fin d))} (hK : Convex ℝ K)
    {y ys w p : EuclideanSpace ℝ (Fin d)} {xb : EuclideanSpace ℝ (Fin n)} {δ : ℝ} (hδ : 0 < δ) (hy : y ∈ Cs) (hys : ys ∈ K)
    (hmax : ∀ u ∈ Cs, dualFun X0 hX0 c E h u ≤ dualFun X0 hX0 c E h ys)
    (hxb : xb ∈ X0) (hmin : ∀ x ∈ X0, ⟪c, xb⟫ - ⟪y, E xb⟫ ≤ ⟪c, x⟫ - ⟪y, E x⟫)
    (hg : h - E xb ≠ 0)
    (hw : w = y + ((dualFun X0 hX0 c E h ys + δ - dualFun X0 hX0 c E h y) / ‖h - E xb‖ ^ 2) • (h - E xb))
    (hp : IsNearest K w p) :
    ‖p - ys‖ ^ 2 ≤ ‖y - ys‖ ^ 2 - (dualFun X0 hX0 c E h ys + δ - dualFun X0 hX0 c E h y) / ‖h - E xb‖ ^ 2 *
      ((1 + corrRatio y w p ^ 2) * (dualFun X0 hX0 c E h ys - dualFun X0 hX0 c E h y) - (1 - corrRatio y w p ^ 2) * δ) := by sorry

end Lee2026
