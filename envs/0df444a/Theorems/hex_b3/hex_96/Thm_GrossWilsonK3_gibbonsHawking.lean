-- Prove2me | Theorems.hex_b3.hex_96.Thm_GrossWilsonK3_gibbonsHawking
-- name    : GrossWilsonK3.gibbonsHawking
-- status  : Open
-- author  : @sideart314
-- created : 2026-12-01T04:28:00.457252+00:00
-- url     : https://prove2.me/theorems/b396cc89-7019-5f9a-97ca-a4582c83799c
-- title:
--   Gibbons–Hawking coordinates for an $S^1$-invariant Ricci-flat metric in canonical form
-- statement:
--   Let $B$ be the open disc of radius $R$ and let $\tau$ be holomorphic on $B$ with $\operatorname{Im}\tau>0$. Let $(W,b)$ be an $S^1$-invariant Ricci-flat metric in canonical form on $X=(\mathbb{C}\times B)/(\mathbb{Z}+\tau(y)\mathbb{Z})$, with Kähler form $\tfrac{i}{2}\big(W(dx+b\,dy)\wedge\overline{(dx+b\,dy)}+W^{-1}dy\wedge d\bar y\big)$, and suppose every fibre has the same volume $\epsilon=\int_{X_y}W\,dx_1\wedge dx_2$.
--
--   Then there are a real function $u$ on $\mathbb{C}\times B$ (the moment map of the $S^1$-action, $du=-W\,dx_2+\operatorname{Re}(iWb\,dy)$) and a function $V$ on $B\times\mathbb{R}\subset\mathbb{R}^3$, in coordinates $(y_1,y_2,u)$, such that:
--
--   1. $V$ is harmonic and positive on $B\times\mathbb{R}$;
--   2. $V(y,s+\epsilon)=V(y,s)$;
--   3. $V(y,u(x,y))=W(x,y)^{-1}$;
--   4. $\int_0^\epsilon V(y,s)\,ds=\operatorname{Im}\tau(y)$, the area of the fibre.
--
--   This is the converse direction of the Gibbons–Hawking Ansatz in Gross–Wilson §2: harmonicity of $V=W^{-1}$ in $(y_1,y_2,u)$ is equivalent to the closedness equations $\partial_yW=\partial_x(Wb)$ and $\partial_y(W\bar b)=\partial_x(W^{-1}+W|b|^2)$.
-- source:
--   M. Gross and P. M. H. Wilson, Large complex structure limits of K3 surfaces, J. Differential Geom. 55 (2000), arXiv:math/0008018v3, §2: the converse construction following Construction 2.6, equations (2.5)–(2.7), and the discussion of S^1-invariant Ricci-flat metrics on elliptic fibrations before Remark 2.7

import Mathlib
import Definitions.hex_ea.hex_89.Def_GrossWilsonK3_CanonicalCoords

open Metric

namespace GrossWilsonK3

theorem gibbonsHawking (R : ℝ) (hR : 0 < R) (τ : ℂ → ℂ)
    (hτ : DifferentiableOn ℂ τ (ball 0 R)) (hτim : ∀ y ∈ ball (0 : ℂ) R, 0 < (τ y).im)
    (W : C2 → ℝ) (b : C2 → ℂ) (hg : IsS1InvRicciFlatCanonical R τ W b) (ε : ℝ)
    (hvol : ∀ y ∈ ball (0 : ℂ) R, canonFibreVolume τ W y = ε) :
    ∃ (u : C2 → ℝ) (V : EuclideanSpace ℝ (Fin 3) → ℝ),
      InnerProductSpace.HarmonicOnNhd V {q | q 0 ^ 2 + q 1 ^ 2 < R ^ 2} ∧
      (∀ q : EuclideanSpace ℝ (Fin 3), q 0 ^ 2 + q 1 ^ 2 < R ^ 2 → 0 < V q) ∧
      (∀ y ∈ ball (0 : ℂ) R, ∀ s : ℝ,
        V (WithLp.toLp 2 ![y.re, y.im, s + ε]) = V (WithLp.toLp 2 ![y.re, y.im, s])) ∧
      (∀ p ∈ tubeOver R, W p * V (WithLp.toLp 2 ![p.2.re, p.2.im, u p]) = 1) ∧
      (∀ y ∈ ball (0 : ℂ) R,
        ∫ s in (0 : ℝ)..ε, V (WithLp.toLp 2 ![y.re, y.im, s]) = (τ y).im) := by
  sorry

end GrossWilsonK3
