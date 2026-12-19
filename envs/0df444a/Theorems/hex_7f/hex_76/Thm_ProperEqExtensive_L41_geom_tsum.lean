-- Prove2me | Theorems.hex_7f.hex_76.Thm_ProperEqExtensive_L41_geom_tsum
-- name    : ProperEqExtensive.L41.geom_tsum
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:06:09.149514+00:00
-- url     : https://prove2.me/theorems/7f76057f-31c0-52d0-b8d9-0e0c3c887d66
-- title:
--   Lemma 4.1: $\sum_{k'>k}\hat\varepsilon^{k'}=\hat\varepsilon^{k+1}/(1-\hat\varepsilon)$ and $\hat\varepsilon^k-\hat\varepsilon^{k+1}/(1-\hat\varepsilon)\ge\frac12\hat\varepsilon^k$
-- statement:
--   Let $0\le\hat\varepsilon\le\tfrac13$ and $k\in\mathbb N$. Then
--
--   $$\sum_{k'=k+1}^{\infty}\hat\varepsilon^{\,k'}=\frac{\hat\varepsilon^{\,k+1}}{1-\hat\varepsilon}\qquad\text{and}\qquad \hat\varepsilon^{\,k}-\frac{\hat\varepsilon^{\,k+1}}{1-\hat\varepsilon}\ \ge\ \frac12\,\hat\varepsilon^{\,k}.$$
--
--   This is the displayed computation in the proof of Lemma 4.1:
--
--   $$\hat\varepsilon^{k}-\sum_{k'\in S}\hat\varepsilon^{k'}\ \ge\ \hat\varepsilon^{k}-\sum_{k'=k+1}^{\infty}\hat\varepsilon^{k'}=\hat\varepsilon^{k}-\frac{\hat\varepsilon^{k+1}}{1-\hat\varepsilon}\ \ge\ \tfrac12\hat\varepsilon^{k}>0\qquad(\hat\varepsilon\le1/3).$$
--
--   It shows that every entry of the constructed strategy is positive, so $x^*$ is a valid fully mixed strategy. The bound $\hat\varepsilon\le1/3$ is used exactly in the last inequality, which is equivalent to $\hat\varepsilon\le\frac12(1-\hat\varepsilon)$.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), proof of Lemma 4.1, displayed geometric-series computation, p. 10 (PDF p. 12).

import Mathlib

namespace ProperEqExtensive.L41

theorem geom_tsum (εh : ℝ) (h0 : 0 ≤ εh) (h1 : εh ≤ 1 / 3) (k : ℕ) :
    ∑' n : ℕ, εh ^ (k + 1 + n) = εh ^ (k + 1) / (1 - εh) ∧
      εh ^ k / 2 ≤ εh ^ k - εh ^ (k + 1) / (1 - εh) := by sorry

end ProperEqExtensive.L41
