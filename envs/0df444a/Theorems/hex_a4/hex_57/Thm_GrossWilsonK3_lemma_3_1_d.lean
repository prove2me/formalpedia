-- Prove2me | Theorems.hex_a4.hex_57.Thm_GrossWilsonK3_lemma_3_1_d
-- name    : GrossWilsonK3.lemma_3_1_d
-- status  : Proved
-- author  : @sideart314
-- created : 2026-11-29T06:29:23.510724+00:00
-- url     : https://prove2.me/theorems/a457227b-8d4b-50a4-a1aa-c0b794548761
-- title:
--   Lemma 3.1(d): positivity of $V_0 + f/\epsilon$
-- statement:
--   Let $0<r\le1$ and let $f$ be a real harmonic function on the disc $D_r$ of radius $r$, continuous up to its boundary, such that
--   $$ f(y)-\frac{1}{4\pi}\log|y|^2>0\qquad\text{for } 0<|y|\le r. $$
--   Then there is $\epsilon_0>0$ such that for all $0<\epsilon<\epsilon_0$,
--   $$ V_0+\frac{f(y)}{\epsilon}>0 $$
--   on $D_r\times\mathbb{R}$, away from the points $\{0\}\times\epsilon\mathbb{Z}$.
--
--   Positivity of $V=V_0+f/\epsilon$ is what makes the Gibbons–Hawking ansatz produce a genuine hyperkähler (Ooguri–Vafa) metric.
--
--   **Formalization Note** The paper leaves continuity of $f$ on the closed disc implicit, and the conclusion can fail without it, so it is assumed explicitly. The condition at $y=0$ is excluded, since $-\log|y|^2=+\infty$ there.
-- source:
--   M. Gross and P.M.H. Wilson, Large complex structure limits of K3 surfaces, J. Differential Geom. 55 (2000), 475-546, arXiv:math/0008018 (v3, April 2001), https://arxiv.org/abs/math/0008018; §3, Lemma 3.1(d) (p. 21)

import Mathlib
import Definitions.hex_01.hex_54.Def_GrossWilsonK3_OoguriVafa

open Filter Real

namespace GrossWilsonK3

theorem lemma_3_1_d (r : ℝ) (hr0 : 0 < r) (hr : r ≤ 1) (f : ℂ → ℝ)
    (hf : InnerProductSpace.HarmonicOnNhd f (Metric.ball 0 r))
    (hfc : ContinuousOn f (Metric.closedBall 0 r))
    (hpos : ∀ y : ℂ, 0 < ‖y‖ → ‖y‖ ≤ r → 0 < f y - 1 / (4 * π) * Real.log (‖y‖ ^ 2)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ p ∈ ovDomain ε, yNorm p < r → 0 < ovV0 ε p + f ⟨p 1, p 2⟩ / ε := by
  sorry

end GrossWilsonK3
