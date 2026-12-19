-- Prove2me | Theorems.hex_d6.hex_0a.Thm_AutobidInapprox_responsive_poa_two_tight
-- name    : AutobidInapprox.responsive_poa_two_tight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:52:51.930907+00:00
-- url     : https://prove2.me/theorems/d60a3bf1-d2b0-5cbf-b794-b464778b237f
-- title:
--   The factor 2 for responsive learning sequences is tight
-- statement:
--   For every $0<\varepsilon\le1$, every horizon $T\ge1$ and all parameters $\alpha,\beta\ge0$, $0\le\mu\le1$, there is an instance $I$ of parallel second-price auctions with two autobidders, two items, nonnegative values, cap $M\ge1$ and no reserve prices, together with an $(\alpha,\beta,\mu)$-approximate responsive learning sequence (Definition 4.7) of length $T$ on $I$, such that
--
--   $$
--   \frac1T\sum_{t=1}^T\mathrm{Wel}(x^{(t)})=1+\varepsilon\qquad\text{while}\qquad \mathrm{OPT}=2 .
--   $$
--
--   Concretely, autobidder $0$ values the items at $(1,\varepsilon)$, autobidder $1$ at $(0,1)$, and $M=2/\varepsilon$. The sequence repeats the autobidding equilibrium $m=(M,1)$ in which autobidder $0$ wins both items.
--
--   Since every responsive learning sequence satisfies $\mathrm{OPT}\le 2W+|N|\beta$, this shows that the factor $2$ is tight for responsive learning sequences, even with exact RoS ($\beta=0$). It is the sequential counterpart of the tightness of the price-of-anarchy bound of Proposition 2.6. The threshold $2e/(2e-1)$ of Theorem 4.9 concerns the harder task of approximating the best responsive sequence, not an arbitrary one.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Proposition 2.6 (p. 7), Definitions 4.6-4.7 and Theorem 4.9 (pp. 20-21)

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The factor 2 for responsive learning sequences is tight** (Proposition 2.6, Definition 4.7 and
Theorem 4.9, arXiv:2602.09110v1, pp. 7, 21). For every `0 < ε ≤ 1`, horizon `T ≥ 1`, `α, β ≥ 0` and
`0 ≤ μ ≤ 1` there is a valid two-bidder, two-item instance without reserve prices and an
`(α, β, μ)`-approximate responsive learning sequence of length `T` with average welfare `1 + ε`,
while the optimal welfare is `2`. -/
theorem responsive_poa_two_tight (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (T : ℕ) (hT : 1 ≤ T)
    (α β μ : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : ℕ → Fin 2 → ℝ) (x : ℕ → Fin 2 → Fin 2 → ℝ),
      I.Valid ∧ I.NoReserve ∧ I.IsResponsive T α β μ m x ∧ I.seqWelfare T x = 1 + ε ∧
      I.optAllocWelfare = 2 := by
  sorry

end AutobidInapprox
