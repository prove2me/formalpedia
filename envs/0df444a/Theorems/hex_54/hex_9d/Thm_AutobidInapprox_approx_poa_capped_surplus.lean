-- Prove2me | Theorems.hex_54.hex_9d.Thm_AutobidInapprox_approx_poa_capped_surplus
-- name    : AutobidInapprox.approx_poa_capped_surplus
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:41:33.893557+00:00
-- url     : https://prove2.me/theorems/549dd3c7-4cc7-5b1c-b9dc-8967824784a5
-- title:
--   Approximate equilibria: $\mathrm{Wel}(y)+\sum_{m_i=M}\mathrm{sur}_i\le2\,\mathrm{Wel}(x)+\beta\,\mathrm{Rev}_{\mathrm{uncapped}}$
-- statement:
--   This result extends the capped-surplus refinement of the price-of-anarchy bound to the approximate autobidding equilibria of Definition 2.5.
--
--   Consider a valid instance without reserve prices, with multiplier cap $M$, a finite set $N$ of autobidders and a finite set $S$ of items. Let $(m,x)$ be a $\beta$-approximate autobidding equilibrium with $\beta\le1$, and let $p_{ij}=\max_{i'\ne i}m_{i'}v_{i'j}$ be the second price faced by $i$ on item $j$. Define the surplus of autobidder $i$ as $\mathrm{sur}_i=\sum_jx_{ij}(v_{ij}-p_{ij})$ and its payment as $\mathrm{Rev}_i=\sum_jx_{ij}p_{ij}$. Then for every fractional allocation $y$,
--
--   $$
--   \mathrm{Wel}(y)+\sum_{i:\,m_i=M}\mathrm{sur}_i\;\le\;2\,\mathrm{Wel}(x)+\beta\sum_{i:\,m_i\ne M}\mathrm{Rev}_i .
--   $$
--
--   For $\beta=0$ this is the exact statement $\mathrm{OPT}+\sum_{m_i=M}\mathrm{sur}_i\le2\,\mathrm{Wel}(x)$. In general, the approximate RoS condition of Definition 2.5 lets each uncapped autobidder overspend by at most a $\beta$ fraction of its payment, and the bound records exactly this error.
--
--   **Formalization Note** The allocation $y$ is arbitrary, so taking the supremum gives the statement for $\mathrm{OPT}$. Prices are the highest competing bids `highestOther`, as in Definition 2.5.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.5 Items 4-5 (p. 9), Proposition 2.6 (p. 9) and its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Capped-surplus refinement of the price of anarchy for approximate equilibria**
(Definition 2.5, p. 9, and Proposition 2.6, p. 9, with its proof in Section A.1, p. 26, of
arXiv:2602.09110v1). Let `(m, x)` be a `β`-approximate autobidding equilibrium with `β ≤ 1` on a
valid instance without reserve prices, and let `y` be any allocation. Writing
`p_{ij} = max_{i' ≠ i} m_{i'} v_{i'j}` for the second price, the welfare of `y` plus the total surplus
`Σ_j x_{ij} (v_{ij} - p_{ij})` of the autobidders at the cap `m_i = M` is at most
`2 Wel(x) + β Σ_{i : m_i ≠ M} Σ_j x_{ij} p_{ij}`. -/
theorem approx_poa_capped_surplus {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)
    (hV : I.Valid) (hNR : I.NoReserve) (β : ℝ) (hβ1 : β ≤ 1) (m : N → ℝ) (x y : N → S → ℝ)
    (heq : I.IsApproxEquilibrium β m x) (hy : IsAllocation y) :
    I.welfare y +
      ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.highestOther m i j) else 0) ≤
      2 * I.welfare x + β * ∑ i, (if m i = I.M then 0 else ∑ j, x i j * I.highestOther m i j) := by
  sorry

end AutobidInapprox
