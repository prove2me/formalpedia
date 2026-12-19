-- Prove2me | Theorems.hex_b8.hex_31.Thm_AutobidInapprox_msafe_bounds
-- name    : AutobidInapprox.msafe_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:20:05.606622+00:00
-- url     : https://prove2.me/theorems/b831baa8-0959-5360-8d14-fa0b20e33b30
-- title:
--   Bounds and monotonicity of the safe multiplier $m_{\mathrm{safe},i}$
-- statement:
--   Let $I$ be an instance with multiplier cap $M\ge1$, and fix an autobidder $i$. Recall (Definition 4.6) that the interval $[1,m_i]$ is *pacing dominated* if some multiplier $m'_i\in(m_i,M]$ has the following property: whatever the other autobidders bid, every item $i$ can obtain with $m'_i$ it already obtains with multiplier $1$. For $0\le\mu\le1$, the safe multiplier (Definition 4.7, Item 2) is
--
--   $$
--   m_{\mathrm{safe},i}(\mu)=(1-\mu)\,\sup\{m_i\ge1:[1,m_i]\text{ is pacing dominated}\},
--   $$
--
--   with the supremum of the empty set taken to be $0$. Then
--
--   $$
--   0\le m_{\mathrm{safe},i}(\mu)\le(1-\mu)M,
--   $$
--
--   and $\mu\mapsto m_{\mathrm{safe},i}(\mu)$ is nonincreasing.
--
--   The upper bound holds because a pacing dominated interval $[1,m_i]$ comes with some $m'_i\le M$ exceeding $m_i$. Item 2 of Definition 4.7 therefore asks for multipliers at least $m_{\mathrm{safe},i}\le(1-\mu)M$, a requirement that every multiplier vector in $[1,M]^N$ can in principle meet. Larger $\mu$ weakens the requirement.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.6 (p. 20) and Definition 4.7, Item 2 (p. 21)

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive

noncomputable section
open Classical

namespace AutobidInapprox
/-- **Bounds on the safe multiplier** (Definitions 4.6 and 4.7, Item 2, arXiv:2602.09110v1,
pp. 20-21). If `M ≥ 1` and `0 ≤ μ ≤ 1`, then for every autobidder `i` the safe multiplier
`m_{safe,i} = (1 − μ) sup{m_i ≥ 1 : [1, m_i] pacing dominated}` satisfies
`0 ≤ m_{safe,i} ≤ (1 − μ) M`, and it is nonincreasing in `μ`. -/
theorem msafe_bounds {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (hM : 1 ≤ I.M)
    (μ : ℝ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (i : N) :
    0 ≤ I.msafe μ i ∧ I.msafe μ i ≤ (1 - μ) * I.M ∧
      ∀ μ' : ℝ, μ ≤ μ' → I.msafe μ' i ≤ I.msafe μ i := by
  sorry

end AutobidInapprox
