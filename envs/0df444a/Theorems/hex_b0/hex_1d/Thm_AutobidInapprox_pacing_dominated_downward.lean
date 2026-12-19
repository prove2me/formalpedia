-- Prove2me | Theorems.hex_b0.hex_1d.Thm_AutobidInapprox_pacing_dominated_downward
-- name    : AutobidInapprox.pacing_dominated_downward
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:21:01.947541+00:00
-- url     : https://prove2.me/theorems/b01d8b25-0a48-566a-967d-5767b3b1b471
-- title:
--   Pacing domination is downward closed; lower bound on $m_{\mathrm{safe},i}$
-- statement:
--   Let $I$ be an instance with multiplier cap $M\ge1$, and fix an autobidder $i$. Suppose the interval $[1,m_i]$ is pacing dominated (Definition 4.6): some $m'_i\in(m_i,M]$ is such that, whatever multipliers $m_{-i}\in[1,M]^{N\setminus\{i\}}$ the others use, every item on which $i$ has a highest bid with $m'_i$ is won by $i$ strictly already with multiplier $1$. Then:
--
--   1. For every $m''_i\le m_i$, the interval $[1,m''_i]$ is pacing dominated as well, with the same witness $m'_i$.
--   2. If moreover $m_i\ge1$, then for every $\mu\le1$ the safe multiplier of Definition 4.7, Item 2, satisfies
--   $$
--   m_{\mathrm{safe},i}(\mu)\ge(1-\mu)\,m_i .
--   $$
--
--   Thus the set of $m_i\ge1$ for which $[1,m_i]$ is pacing dominated is an initial segment of $[1,M)$. The safe multiplier $m_{\mathrm{safe},i}=(1-\mu)\sup$ of this segment is at least a $(1-\mu)$ fraction of each of its members.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.6 (p. 20) and Definition 4.7, Item 2 (p. 21)

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive

noncomputable section
open Classical

namespace AutobidInapprox
/-- **Pacing domination is downward closed** (Definition 4.6, arXiv:2602.09110v1, p. 20). If the
interval `[1, m_i]` is pacing dominated for autobidder `i` and `m''_i ≤ m_i`, then `[1, m''_i]` is
pacing dominated as well. Consequently, if some interval `[1, m_i]` with `m_i ≥ 1` is pacing
dominated, the safe multiplier satisfies `m_{safe,i} ≥ (1 − μ) m_i` for every `μ ≤ 1`. -/
theorem pacing_dominated_downward {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)
    (hM : 1 ≤ I.M) (i : N) (mi mi' : ℝ) (hle : mi' ≤ mi) (h : I.PacingDominated i mi) :
    I.PacingDominated i mi' ∧
      ∀ μ : ℝ, μ ≤ 1 → 1 ≤ mi → (1 - μ) * mi ≤ I.msafe μ i := by
  sorry

end AutobidInapprox
