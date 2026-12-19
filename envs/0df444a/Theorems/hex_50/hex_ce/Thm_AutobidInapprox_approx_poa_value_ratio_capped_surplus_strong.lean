-- Prove2me | Theorems.hex_50.hex_ce.Thm_AutobidInapprox_approx_poa_value_ratio_capped_surplus_strong
-- name    : AutobidInapprox.approx_poa_value_ratio_capped_surplus_strong
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T13:35:32.684799+00:00
-- url     : https://prove2.me/theorems/50ceea3b-b811-50ad-9305-91b3398db17d
-- title:
--   Approximate equilibria: $\rho\,\mathrm{OPT}+(\rho-1)\mathrm{cs}\le(2\rho-1)\mathrm{Wel}+(\rho-1)\beta\,\mathrm{nc}$
-- statement:
--   This is a sharper price-of-anarchy bound with capped surplus for approximate autobidding equilibria on instances with a bounded value ratio.
--
--   Let $(m,x)$ be a $\beta$-approximate autobidding equilibrium with $\beta<1$ on an instance without reserve prices and with nonnegative values. Suppose the positive values on each item are within a factor $\rho\ge1$ of each other. With $\mathrm{hp}_{ij}$ the highest competing bid, define
--
--   $$
--   \mathrm{cs}=\sum_{i:\,m_i=M}\sum_jx_{ij}(v_{ij}-\mathrm{hp}_{ij}),\qquad \mathrm{nc}=\sum_{i:\,m_i\ne M}\sum_jx_{ij}\,\mathrm{hp}_{ij}.
--   $$
--
--   Then
--
--   $$
--   \rho\,\mathrm{OPT}+(\rho-1)\,\mathrm{cs}\le(2\rho-1)\,\mathrm{Wel}(x)+(\rho-1)\,\beta\,\mathrm{nc}.
--   $$
--
--   Because the capped surplus is at most the welfare, this implies the bound
--
--   $$
--   \rho\,\mathrm{OPT}+(\rho-1+\beta)\mathrm{cs}\le(2\rho-1+\beta)\mathrm{Wel}+\beta(\rho-1+\beta)\mathrm{nc}
--   $$
--
--   obtained from the argument of Proposition 2.6.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.5 (p. 9) and the argument of Proposition 2.6 (p. 9) with its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **A sharper value-ratio price-of-anarchy bound with capped surplus for approximate equilibria**
(Definition 2.5, p. 9, of arXiv:2602.09110v1, with the argument of Proposition 2.6, p. 9, and its
proof in Section A.1, p. 26). Let `(m, x)` be a `β`-approximate autobidding equilibrium with
`β < 1` on a no-reserve instance with nonnegative values whose positive values on each item are
within a factor `ρ ≥ 1` of each other. With `cs = Σ_{i : m_i = M} Σ_j x_{ij} (v_{ij} - hp_{ij})`
and `nc = Σ_{i : m_i ≠ M} Σ_j x_{ij} hp_{ij}`,
`ρ · OPT + (ρ - 1) cs ≤ (2ρ - 1) Wel(x) + (ρ - 1) β nc`. -/
theorem approx_poa_value_ratio_capped_surplus_strong {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hNR : I.NoReserve) (β : ℝ) (hβ1 : β < 1)
    (m : N → ℝ) (x : N → S → ℝ) (heq : I.IsApproxEquilibrium β m x)
    (ρ : ℝ) (hρ1 : 1 ≤ ρ) (hρ : ∀ i i' j, 0 < I.val i j → I.val i' j ≤ ρ * I.val i j) :
    ρ * I.optAllocWelfare +
      (ρ - 1) * ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.highestOther m i j) else 0) ≤
      (2 * ρ - 1) * I.welfare x +
        (ρ - 1) * β * ∑ i, (if m i = I.M then 0 else ∑ j, x i j * I.highestOther m i j) := by
  sorry

end AutobidInapprox
