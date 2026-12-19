-- Prove2me | Theorems.hex_51.hex_96.Thm_AutobidInapprox_approx_poa_value_ratio_capped_surplus
-- name    : AutobidInapprox.approx_poa_value_ratio_capped_surplus
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:32:51.774577+00:00
-- url     : https://prove2.me/theorems/51960b14-0676-57eb-ad8f-57fb572d8ddc
-- title:
--   Value ratio $\rho$, approximate: $\rho\,\mathrm{Wel}(y)+(\rho-1+\beta)\mathrm{cs}\le(2\rho-1+\beta)\mathrm{Wel}(x)+\beta(\rho-1+\beta)\mathrm{nc}$
-- statement:
--   This is the approximate-equilibrium version of the capped-surplus refinement of the price-of-anarchy bound with parameter $\rho$.
--
--   **Setting.** Let $(m,x)$ be a $\beta$-approximate autobidding equilibrium (Definition 2.5) with $0\le\beta\le1$ on a valid instance without reserve prices, such that on every item any two values are within a factor $\rho\ge1$ ($v_{i'j}\le\rho\,v_{ij}$ whenever $v_{ij}>0$). Let $y$ be any allocation, and let $h_{ij}$ be the highest competing bid faced by autobidder $i$ on item $j$. Define:
--
--   1. the surplus of the capped autobidders, $\displaystyle\mathrm{cs}=\sum_{i:\,m_i=M}\sum_jx_{ij}(v_{ij}-h_{ij})$;
--   2. the payments of the other autobidders, $\displaystyle\mathrm{nc}=\sum_{i:\,m_i\ne M}\sum_jx_{ij}h_{ij}$.
--
--   **Claim.**
--
--   $$
--   \rho\,\mathrm{Wel}(y)+(\rho-1+\beta)\,\mathrm{cs}\le(2\rho-1+\beta)\,\mathrm{Wel}(x)+\beta(\rho-1+\beta)\,\mathrm{nc}.
--   $$
--
--   At $\beta=0$ this is the exact bound $\rho\,\mathrm{OPT}+(\rho-1)\,\mathrm{cs}\le(2\rho-1)\,\mathrm{Wel}$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.5 (p. 8), Proposition 2.6 (p. 9) and its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Value-ratio price of anarchy with the capped surplus, for approximate equilibria**
(Definition 2.5, p. 8, and the argument of Proposition 2.6, p. 9, with its proof in Section A.1,
p. 26, of arXiv:2602.09110v1). Let `(m, x)` be a `β`-approximate autobidding equilibrium with
`0 ≤ β ≤ 1` on a valid instance without reserve prices such that on every item any two values are within a factor `ρ ≥ 1` (`v_{i'j} ≤ ρ v_{ij}` whenever `v_{ij} > 0`), and let `y` be any allocation.
Write `cs = Σ_{i : m_i = M} Σ_j x_{ij} (v_{ij} - h_{ij})` and
`nc = Σ_{i : m_i ≠ M} Σ_j x_{ij} h_{ij}` (`h` = highest competing bid). Then
`ρ · Wel(y) + (ρ - 1 + β) · cs ≤ (2ρ - 1 + β) · Wel(x) + β (ρ - 1 + β) · nc`. -/
theorem approx_poa_value_ratio_capped_surplus {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hV : I.Valid) (hNR : I.NoReserve) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (m : N → ℝ) (x y : N → S → ℝ) (heq : I.IsApproxEquilibrium β m x) (hy : IsAllocation y)
    (ρ : ℝ) (hρ1 : 1 ≤ ρ) (hρ : ∀ i i' j, 0 < I.val i j → I.val i' j ≤ ρ * I.val i j) :
    ρ * I.welfare y +
      (ρ - 1 + β) *
        ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.highestOther m i j) else 0) ≤
      (2 * ρ - 1 + β) * I.welfare x +
        β * (ρ - 1 + β) *
          ∑ i, (if m i = I.M then 0 else ∑ j, x i j * I.highestOther m i j) := by
  sorry

end AutobidInapprox
