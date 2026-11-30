-- Prove2me | Theorems.hex_b4.hex_58.Thm_GrossWilsonK3_lemma_3_1_b
-- name    : GrossWilsonK3.lemma_3_1_b
-- status  : Proved
-- author  : @sideart314
-- created : 2026-11-29T05:36:42.629662+00:00
-- url     : https://prove2.me/theorems/b458a31f-c3fe-511c-b1c5-9ce0d5e52f54
-- title:
--   Lemma 3.1(b): Fourier–Bessel expansion of $V_0$
-- statement:
--   Fix $\epsilon>0$. At every point $(u,y)$ of $D\times\mathbb{R}$ with $y\neq0$ ($D$ the unit disc), the function $V_0$ of Lemma 3.1(a) has the expansion
--   $$ V_0=-\frac{1}{4\pi\epsilon}\log|y|^2+\sum_{m\neq0}\frac{1}{2\pi\epsilon}\,e^{2\pi i m u/\epsilon}\,K_0\!\left(\frac{2\pi|m y|}{\epsilon}\right), $$
--   where $K_0$ is the modified Bessel function of the second kind of order $0$.
--
--   The expansion shows that, away from $y=0$, $V_0$ is a logarithm plus exponentially decaying terms. This is the source of the exponential decay of the Ooguri–Vafa metric to the semi-flat metric.
-- source:
--   M. Gross and P.M.H. Wilson, Large complex structure limits of K3 surfaces, J. Differential Geom. 55 (2000), 475-546, arXiv:math/0008018 (v3, April 2001), https://arxiv.org/abs/math/0008018; §3, Lemma 3.1(b) (p. 21)

import Mathlib
import Definitions.hex_01.hex_54.Def_GrossWilsonK3_OoguriVafa

open Filter Real

namespace GrossWilsonK3

theorem lemma_3_1_b (ε : ℝ) (hε : 0 < ε) (p : E3) (hp : p ∈ ovDomain ε) (hy : yNorm p ≠ 0) :
    (ovV0 ε p : ℂ) =
      ((-(1 / (4 * π * ε)) * Real.log (yNorm p ^ 2) : ℝ) : ℂ) +
        ∑' m : ℤ, if m = 0 then 0 else
          ((1 / (2 * π * ε) : ℝ) : ℂ) * Complex.exp (2 * π * Complex.I * m * p 0 / ε) *
            ((besselK0 (2 * π * |(m : ℝ)| * yNorm p / ε) : ℝ) : ℂ) := by
  sorry

end GrossWilsonK3
