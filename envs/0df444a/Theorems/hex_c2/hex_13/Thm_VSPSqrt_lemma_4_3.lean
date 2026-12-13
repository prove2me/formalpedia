-- Prove2me | Theorems.hex_c2.hex_13.Thm_VSPSqrt_lemma_4_3
-- name    : VSPSqrt.lemma_4_3
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T19:41:10.181488+00:00
-- url     : https://prove2.me/theorems/c2132a67-87e2-5bbe-8cec-6097fe5595c5
-- title:
--   Lemma 4.3 — bulk tilted moments
-- statement:
--   There is an absolute constant $C>0$ with the following property. Let $E\subseteq\mathbb R^n$, $W=E^\perp$, and let $\varphi$ be a probability density on $W$ (relative to $\gamma_W$) with $\varphi\le e^\sigma$ a.e. and $\varphi\gamma_W$ of class $\mathrm{SG}(B_1)$, $B_1=5$. Let $v=a+ib$ with $a,b\in E$, so $|v|^2=|a|^2+|b|^2$. Then for all $k$, all integers $1\le j\le2k$, and all real $p\ge2k$,
--   $$\|\nu_j(v)\|_{L^{p/j}(G)}\le\bigl(Cj(\sigma+|v|^2+k^2+p)\bigr)^j .$$
--
--   This controls the bulk part of $\kappa_l$, where signed moments avoid dimension-dependent growth.
-- source:
--   C. Wang, "Tight Bounds on the Randomized Communication Complexity of Vector-in-Subspace", arXiv:2610.30052 (2026), https://arxiv.org/abs/2610.30052, Section 4.2, Lemma 4.3, p. 14

import Mathlib
import Definitions.hex_46.hex_06.Def_VSPSqrt_Component
import Definitions.hex_79.hex_e8.Def_VSPSqrt_Bulk

open MeasureTheory ProbabilityTheory Complex

namespace VSPSqrt
theorem lemma_4_3 :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (E : Submodule ℝ (Vec n)) (φ : Vec n → ℝ) (σ : ℝ),
      IsSGDensityOn Eᗮ φ σ B1 →
      ∀ (k : ℕ) (a b : Vec n), a ∈ E → b ∈ E →
      ∀ j : ℕ, 1 ≤ j → j ≤ 2 * k → ∀ p : ℝ, 2 * (k : ℝ) ≤ p →
        eLpNorm (tiltedMoment E φ j a b) (ENNReal.ofReal (p / j)) (goe n) ≤
          ENNReal.ofReal ((C * j * (σ + (‖a‖ ^ 2 + ‖b‖ ^ 2) + (k : ℝ) ^ 2 + p)) ^ j) := by sorry
end VSPSqrt
