-- Prove2me | Theorems.hex_4c.hex_59.Thm_GrossWilsonK3_lemma_3_1_c
-- name    : GrossWilsonK3.lemma_3_1_c
-- status  : Proved
-- author  : @sideart314
-- created : 2026-11-29T05:45:09.393112+00:00
-- url     : https://prove2.me/theorems/4c59dad7-152a-42ac-86cb-9ba6c00c3d1d
-- title:
--   Lemma 3.1(c): $V_0$ is exponentially close to $-\frac{1}{4\pi\epsilon}\log|y|^2$
-- statement:
--   There is a constant $C$ with the following property. For every $0<r_0<1$ there is $\epsilon_0>0$ such that for all $0<\epsilon<\epsilon_0$ and all points of $D\times\mathbb{R}$ with $|y|>r_0$,
--   $$ \left|V_0+\frac{1}{4\pi\epsilon}\log|y|^2\right|\le\frac{C}{\epsilon}\,e^{-2\pi|y|/\epsilon}. $$
--
--   This quantifies how fast the Ooguri–Vafa potential approaches the potential of the semi-flat metric as $\epsilon\to0$.
-- source:
--   M. Gross and P.M.H. Wilson, Large complex structure limits of K3 surfaces, J. Differential Geom. 55 (2000), 475-546, arXiv:math/0008018 (v3, April 2001), https://arxiv.org/abs/math/0008018; §3, Lemma 3.1(c) (p. 21)

import Mathlib
import Definitions.hex_01.hex_54.Def_GrossWilsonK3_OoguriVafa

open Filter Real

namespace GrossWilsonK3

theorem lemma_3_1_c :
    ∃ C : ℝ, ∀ r₀ : ℝ, 0 < r₀ → r₀ < 1 → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ p ∈ ovDomain ε, r₀ < yNorm p →
        |ovV0 ε p + 1 / (4 * π * ε) * Real.log (yNorm p ^ 2)| ≤
          C / ε * Real.exp (-2 * π * yNorm p / ε) := by
  sorry

end GrossWilsonK3
