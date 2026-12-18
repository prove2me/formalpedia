-- Prove2me | Theorems.hex_a7.hex_df.Thm_OneBitRenyi_theorem_5_2
-- name    : OneBitRenyi.theorem_5_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:21:04.395913+00:00
-- url     : https://prove2.me/theorems/a7df5e0f-2cfb-552b-9644-ec674168a0b5
-- title:
--   Theorem 5.2 — asymptotically sharp regular radius: $\Gamma_{r,d}^2\to16r^2-7r$ with gap at most $16r^2/d$
-- statement:
--   For $r,d\ge2$ and $k=2d$,
--
--   $$
--   \Gamma_{r,d}^2\le16r^2-7r,\qquad \Gamma_{r,d}^2\ge\frac{r(3k-4)^2}{k(k-1)}+16r(r-1)\Big(1-\frac1k\Big)^2\quad(63).
--   $$
--
--   For every fixed $r\ge2$, $\lim_{d\to\infty}\Gamma_{r,d}^2=16r^2-7r$ (64), and $0\le16r^2-7r-\Gamma_{r,d}^2\le16r^2/d$ for all $r,d\ge2$ (65).
--
--   Differences from the source: none.
-- source:
--   G. Zhen, C. Zhu, R. Chen, X. Wang, Almost One Bit Violation of Minimum-Output Rényi Entropy Additivity Simultaneously at All Orders, arXiv:2609.18747v1, Theorem 5.2, p. 19

import Mathlib
import Definitions.hex_26.hex_d3.Def_OneBitRenyi_Model
import Definitions.hex_79.hex_3f.Def_OneBitRenyi_Regular

open Filter Topology

namespace OneBitRenyi

/-- **Theorem 5.2** (asymptotically sharp regular radius), arXiv:2609.18747v1, p. 19. For
`r, d ≥ 2` and `k = 2d`: `Γ_{r,d}² ≤ 16r² − 7r` and
`Γ_{r,d}² ≥ r(3k − 4)²/(k(k − 1)) + 16r(r − 1)(1 − 1/k)²` (63); for every fixed `r ≥ 2`,
`lim_{d→∞} Γ_{r,d}² = 16r² − 7r` (64); and `0 ≤ 16r² − 7r − Γ_{r,d}² ≤ 16r²/d` for `r, d ≥ 2` (65). -/
theorem theorem_5_2 :
    (∀ r d : ℕ, 2 ≤ r → 2 ≤ d → GammaRD r d ^ 2 ≤ 16 * (r : ℝ) ^ 2 - 7 * r) ∧
    (∀ r d : ℕ, 2 ≤ r → 2 ≤ d →
      (r : ℝ) * (3 * (2 * d : ℝ) - 4) ^ 2 / ((2 * d : ℝ) * (2 * d - 1)) +
        16 * r * (r - 1) * (1 - 1 / (2 * d : ℝ)) ^ 2 ≤ GammaRD r d ^ 2) ∧
    (∀ r : ℕ, 2 ≤ r →
      Tendsto (fun d : ℕ => GammaRD r d ^ 2) atTop (𝓝 (16 * (r : ℝ) ^ 2 - 7 * r))) ∧
    (∀ r d : ℕ, 2 ≤ r → 2 ≤ d →
      0 ≤ 16 * (r : ℝ) ^ 2 - 7 * r - GammaRD r d ^ 2 ∧
      16 * (r : ℝ) ^ 2 - 7 * r - GammaRD r d ^ 2 ≤ 16 * (r : ℝ) ^ 2 / d) := by sorry

end OneBitRenyi
