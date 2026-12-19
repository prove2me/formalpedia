-- Prove2me | Theorems.hex_5f.hex_13.Thm_AutobidInapprox_signal_gap_needs_spread
-- name    : AutobidInapprox.signal_gap_needs_spread
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:58:57.452487+00:00
-- url     : https://prove2.me/theorems/5f13470d-6895-5530-a5b0-f7739dfcbe35
-- title:
--   Under $\gamma$-signals, a gap $2/(1+\gamma)$ needs multipliers differing by a factor $1/\gamma$
-- statement:
--   Let $I$ be an instance with nonnegative values whose reserve prices are $\gamma$-approximate signals with $0\le\gamma<1$ (Definition 3.16). Let $(m,x)$ be an autobidding equilibrium in which every item is fully allocated and the liquid welfare is positive. Suppose
--
--   $$
--   2\,\mathrm{LWel}(x)\;\le\;(1+\gamma)\,\sup_{x^*}\mathrm{LWel}(x^*),
--   $$
--
--   that is, the equilibrium is no better than a $2/(1+\gamma)$-approximation. Then there are autobidders $i,i'$ with
--
--   $$
--   m_{i'}\;\le\;\gamma\,m_i ,
--   $$
--
--   so the largest and smallest multipliers differ by a factor of at least $1/\gamma$.
--
--   Theorem 3.19 shows that, under signals, approximating the optimal equilibrium within $2/(1+\gamma+\varepsilon)$ is NP-hard. This statement shows that equilibria attaining a gap of $2/(1+\gamma)$ must have widely spread multipliers. In particular, for $\gamma=0$ no equilibrium has $2\,\mathrm{LWel}\le\mathrm{OPT}$ at all, because the conclusion $m_{i'}\le0$ is impossible.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 (p. 8), Definition 3.16 (p. 17), Theorem 3.19 and the PoA discussion of Section 3.4 (p. 18)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_04.hex_06.Def_AutobidInapprox_Signals

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Under γ-signal reserves, a welfare gap `2/(1 + γ)` needs multipliers differing by a factor
`1/γ`** (Definition 3.16, arXiv:2602.09110v1, p. 17, and the threshold `2/(1 + γ + ε)` of
Theorem 3.19, p. 18). At an autobidding equilibrium with γ-approximate signals as reserve prices
(`0 ≤ γ < 1`), nonnegative values, every item fully allocated and positive liquid welfare, if
`2 · LWel(x) ≤ (1 + γ) · sup LWel(x*)`, then there are autobidders `i, i'` with
`m_{i'} ≤ γ · m_i`. -/
theorem signal_gap_needs_spread {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hsig : I.GammaSignals γ) (m : N → ℝ) (x : N → S → ℝ) (heq : I.IsEquilibrium m x)
    (hfull : ∀ j, ∑ i, x i j = 1) (hW : 0 < I.welfare x)
    (hgap : 2 * I.welfare x ≤ (1 + γ) * I.optAllocWelfare) :
    ∃ i i', m i' ≤ γ * m i := by
  sorry

end AutobidInapprox
