-- Prove2me | Theorems.hex_8d.hex_b4.Thm_AutobidInapprox_approx_equilibrium_mono
-- name    : AutobidInapprox.approx_equilibrium_mono
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:11:44.216236+00:00
-- url     : https://prove2.me/theorems/8db4af1d-5300-52ee-9e1a-983ae0acbced
-- title:
--   Approximate equilibria are monotone in the slack $\beta$
-- statement:
--   Let $I$ be an instance of parallel second-price auctions with nonnegative values $v_{ij}\ge0$. If $(m,x)$ is a $\beta$-approximate autobidding equilibrium (Definition 2.5) and $\beta'\ge\beta$, then $(m,x)$ is also a $\beta'$-approximate autobidding equilibrium.
--
--   Each approximate condition only weakens as the slack grows:
--
--   $$
--   (1-\beta')\,m_{i'}v_{i'j}\le(1-\beta)\,m_{i'}v_{i'j}\le m_iv_{ij},\qquad (1-\beta')P_i\le(1-\beta)P_i\le V_i,\qquad V_i\le(1+\beta)P_i\le(1+\beta')P_i,
--   $$
--
--   where $V_i=\sum_jx_{ij}v_{ij}$ is autobidder $i$'s value and $P_i=\sum_jx_{ij}p_{ij}\ge0$ its payment. Hence the family of sets of $\beta$-approximate equilibria is nested and increasing in $\beta$. In particular, hardness results stated for small slack transfer to every smaller slack, and existence results transfer to every larger slack.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.5 (p. 9)

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

noncomputable section
open Classical

namespace AutobidInapprox
/-- **Approximate equilibria are monotone in `β`** (Definition 2.5, arXiv:2602.09110v1, p. 9). With
nonnegative values, every `β`-approximate autobidding equilibrium is a `β'`-approximate autobidding
equilibrium for every `β' ≥ β`. -/
theorem approx_equilibrium_mono {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)
    (hv : ∀ i j, 0 ≤ I.val i j) (β β' : ℝ) (hβ : β ≤ β') (m : N → ℝ) (x : N → S → ℝ)
    (h : I.IsApproxEquilibrium β m x) : I.IsApproxEquilibrium β' m x := by
  sorry

end AutobidInapprox
