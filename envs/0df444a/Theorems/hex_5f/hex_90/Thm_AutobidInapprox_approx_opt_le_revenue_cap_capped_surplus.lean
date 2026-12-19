-- Prove2me | Theorems.hex_5f.hex_90.Thm_AutobidInapprox_approx_opt_le_revenue_cap_capped_surplus
-- name    : AutobidInapprox.approx_opt_le_revenue_cap_capped_surplus
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:58:20.550606+00:00
-- url     : https://prove2.me/theorems/5f90c88b-b5e1-5ef9-a43b-f3dea673252a
-- title:
--   Approximate equilibria: $M\,\mathrm{Wel}(y)\le(2M-1+\beta)\mathrm{Rev}+M\,\mathrm{cs}+\beta(3M-2+2\beta)\mathrm{nc}$
-- statement:
--   This result is the approximate-equilibrium version of the revenue guarantee $M\cdot\mathrm{OPT}\le(2M-1)\,\mathrm{Rev}+M\cdot\mathrm{cs}$.
--
--   **Setting.** Let $(m,x)$ be a $\beta$-approximate autobidding equilibrium (Definition 2.5) with $0\le\beta\le1$ on a valid instance without reserve prices and with cap $M$, and let $y$ be any allocation. Write $h_{ij}$ for the highest competing bid faced by autobidder $i$ on item $j$, and define:
--
--   1. the surplus of the autobidders at the cap, $\displaystyle\mathrm{cs}=\sum_{i:\,m_i=M}\sum_jx_{ij}(v_{ij}-h_{ij})$;
--   2. the payments of the other autobidders, $\displaystyle\mathrm{nc}=\sum_{i:\,m_i\ne M}\sum_jx_{ij}h_{ij}$.
--
--   **Claim.**
--
--   $$
--   M\cdot\mathrm{Wel}(y)\le(2M-1+\beta)\,\mathrm{Rev}(m,x)+M\cdot\mathrm{cs}+\beta\,(3M-2+2\beta)\,\mathrm{nc}.
--   $$
--
--   At $\beta=0$ it reduces to the exact revenue form $M\cdot\mathrm{OPT}\le(2M-1)\,\mathrm{Rev}+M\cdot\mathrm{cs}$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.5 (p. 8), Proposition 2.6 (p. 9) and its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Revenue guarantee up to the capped surplus for approximate equilibria** (Definition 2.5,
p. 8, and the argument of Proposition 2.6, p. 9, with its proof in Section A.1, p. 26, of
arXiv:2602.09110v1). Let `(m, x)` be a `β`-approximate autobidding equilibrium with `0 ≤ β ≤ 1` on a
valid instance without reserve prices and cap `M`, and let `y` be any allocation. With
`cs = Σ_{i : m_i = M} Σ_j x_{ij} (v_{ij} - h_{ij})` and `nc = Σ_{i : m_i ≠ M} Σ_j x_{ij} h_{ij}`
(`h` = highest competing bid),
`M · Wel(y) ≤ (2M - 1 + β) · Rev(m, x) + M · cs + β (3M - 2 + 2β) · nc`.
At `β = 0` this is `M · OPT ≤ (2M - 1) · Rev + M · cs`. -/
theorem approx_opt_le_revenue_cap_capped_surplus {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hV : I.Valid) (hNR : I.NoReserve) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (m : N → ℝ) (x y : N → S → ℝ) (heq : I.IsApproxEquilibrium β m x) (hy : IsAllocation y) :
    I.M * I.welfare y ≤
      (2 * I.M - 1 + β) * I.revenue m x +
        I.M * ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.highestOther m i j) else 0) +
        β * (3 * I.M - 2 + 2 * β) * ∑ i, (if m i = I.M then 0 else ∑ j, x i j * I.highestOther m i j) := by
  sorry

end AutobidInapprox
