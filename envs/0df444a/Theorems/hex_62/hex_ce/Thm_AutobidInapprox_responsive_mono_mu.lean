-- Prove2me | Theorems.hex_62.hex_ce.Thm_AutobidInapprox_responsive_mono_mu
-- name    : AutobidInapprox.responsive_mono_mu
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:22:53.555439+00:00
-- url     : https://prove2.me/theorems/62cec457-e5cf-58eb-a0d4-d0285ce9bccc
-- title:
--   Responsive learning sequences are monotone in $\mu$
-- statement:
--   Let $I$ be an instance of parallel second-price auctions and $\mu\le\mu'$. Every $(\alpha,\beta,\mu)$-approximate responsive learning sequence (Definition 4.7) is an $(\alpha,\beta,\mu')$-approximate responsive learning sequence.
--
--   The parameter $\mu$ enters Definition 4.7 only through the safe multipliers
--
--   $$
--   m_{\mathrm{safe},i}(\mu)=(1-\mu)\sup\{m_i\ge1:[1,m_i]\text{ is pacing dominated}\},
--   $$
--
--   and $m_{\mathrm{safe},i}(\mu')\le m_{\mathrm{safe},i}(\mu)$ because the supremum is nonnegative. Hence Item 2, $m^{(t)}_i\ge m_{\mathrm{safe},i}$, becomes weaker. In Item 3 the required lower bound $\min\{M,(1+cs)\,m_{\mathrm{safe},i}\}$ on the average multiplier also becomes weaker, since $1+cs>0$.
--
--   Together with the monotonicity in $\alpha$ and $\beta$, the class of $(\alpha,\beta,\mu)$-approximate responsive learning sequences grows with each of the three parameters.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.7 (p. 21)

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive

noncomputable section
open Classical

namespace AutobidInapprox
/-- **Responsive learning sequences are monotone in `μ`** (Definition 4.7, arXiv:2602.09110v1,
p. 21). Since the safe multipliers `m_{safe,i} = (1 − μ) sup{…}` are nonincreasing in `μ`, an
`(α, β, μ)`-approximate responsive learning sequence is an `(α, β, μ')`-approximate responsive
learning sequence for every `μ' ≥ μ`. -/
theorem responsive_mono_mu {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (T : ℕ)
    (α β μ μ' : ℝ) (hμ : μ ≤ μ') (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ)
    (h : I.IsResponsive T α β μ m x) : I.IsResponsive T α β μ' m x := by
  sorry

end AutobidInapprox
