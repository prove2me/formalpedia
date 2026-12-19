-- Prove2me | Theorems.hex_b4.hex_d0.Thm_AutobidInapprox_approx_welfare_loss_le_revenue_cap
-- name    : AutobidInapprox.approx_welfare_loss_le_revenue_cap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:46:04.422863+00:00
-- url     : https://prove2.me/theorems/b4d0b2a7-4f4f-5480-a912-eebc3e170c07
-- title:
--   Approximate equilibria: welfare loss at most $\bigl(1-\frac{1-\beta}{M}\bigr)$ times revenue
-- statement:
--   Let $I$ be an instance with at least one autobidder, nonnegative values, no reserve prices, and multiplier cap $M\ge1$. Let $0\le\beta\le1$, let $(m,x)$ be a $\beta$-approximate autobidding equilibrium (Definition 2.5), and let $y$ be any allocation. Then
--
--   $$
--   M\bigl(\mathrm{Wel}(y)-\mathrm{Wel}(x)\bigr)\;\le\;(M-1+\beta)\cdot\mathrm{Rev}(m,x).
--   $$
--
--   The welfare lost relative to any allocation is therefore at most a $\bigl(1-\tfrac{1-\beta}{M}\bigr)$ fraction of the revenue. For $\beta=0$ this is the exact-equilibrium bound $M(\mathrm{OPT}-\mathrm{Wel})\le(M-1)\mathrm{Rev}$. For every $\beta$ it sharpens the cap-free bound $\mathrm{Wel}(y)-\mathrm{Wel}(x)\le\mathrm{Rev}(m,x)$.
--
--   The bound is attained. The instance with values $v=\begin{pmatrix}1-\beta&(1-\beta)(M-1)\\M&0\end{pmatrix}$ has a $\beta$-approximate equilibrium with revenue $M$ and an allocation $y$ with welfare gain exactly $M-1+\beta$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.5 (p. 9), Proposition 2.6 (p. 9) and its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Welfare loss versus revenue under cap `M` for approximate equilibria** (Definition 2.5 and the
argument of Proposition 2.6, arXiv:2602.09110v1, pp. 8-9 and Section A.1, p. 26). Let `(m, x)` be a
`β`-approximate autobidding equilibrium with `0 ≤ β ≤ 1` on a valid instance without reserve prices
and at least one autobidder, and let `y` be any allocation. Then
`M · (Wel(y) − Wel(x)) ≤ (M − 1 + β) · Rev(m, x)`. -/
theorem approx_welfare_loss_le_revenue_cap {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hV : I.Valid) (hNR : I.NoReserve) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (m : N → ℝ) (x y : N → S → ℝ) (heq : I.IsApproxEquilibrium β m x) (hy : IsAllocation y) :
    I.M * (I.welfare y - I.welfare x) ≤ (I.M - 1 + β) * I.revenue m x := by
  sorry

end AutobidInapprox
