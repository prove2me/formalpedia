-- Prove2me | Theorems.hex_d1.hex_d5.Thm_AutobidInapprox_welfare_loss_le_inefficient_winners_value_ratio
-- name    : AutobidInapprox.welfare_loss_le_inefficient_winners_value_ratio
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:24:16.834682+00:00
-- url     : https://prove2.me/theorems/d1d538c7-b5df-5ab7-9e2c-bf578af2e130
-- title:
--   $\rho(\mathrm{OPT}-\mathrm{Wel})\le(\rho-1)\cdot$ welfare of the inefficient winners
-- statement:
--   This result refines the value-ratio form of the welfare-loss bound of Proposition 2.6 by charging only the inefficient winners.
--
--   Consider an instance without reserve prices, with a finite nonempty set $N$ of autobidders, a finite set $S$ of items and nonnegative values $v_{ij}\ge0$. Assume that positive values on each item differ by a factor at most $\rho\ge1$: $v_{i'j}\le\rho\,v_{ij}$ whenever $v_{ij}>0$. Let $v^\star_j=\max_{i'}v_{i'j}$, and let $(m,x)$ be an autobidding equilibrium. Call $i$ an **inefficient winner** if $x_{ij}>0$ for some item $j$ with $v_{ij}<v^\star_j$, and let $W$ be the set of inefficient winners. Then
--
--   $$
--   \rho\Bigl(\sup_{x^\ast}\mathrm{Wel}(x^\ast)-\mathrm{Wel}(x)\Bigr)\;\le\;(\rho-1)\sum_{i\in W}\sum_{j\in S}x_{ij}v_{ij}.
--   $$
--
--   Taking $W=N$ gives $\rho\,\mathrm{OPT}\le(2\rho-1)\,\mathrm{Wel}(x)$, the price-of-anarchy bound $2-\tfrac1\rho$. The refinement localizes the loss to the autobidders that win some share below the top value. Together with the cap version, the factor can be taken to be $1-\tfrac1{\min(M,\rho)}$.
--
--   **Formalization Note** The value-ratio condition is `∀ i i' j, 0 < v i j → v i' j ≤ ρ * v i j`. No condition is imposed on items where the winner's value is zero; such a winner cannot be inefficient in an equilibrium.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 (p. 8), Proposition 2.6 (p. 9) and its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Value-ratio inefficient-winner bound** (a refinement of Proposition 2.6, arXiv:2602.09110v1,
p. 9, following its proof in Section A.1, p. 26). In an autobidding equilibrium `(m, x)` of a
no-reserve instance with nonnegative values in which positive values on each item differ by a factor
at most `ρ ≥ 1` (`v_{i'j} ≤ ρ v_{ij}` whenever `v_{ij} > 0`), call `i` an *inefficient winner* if
`x_{ij} > 0` for some item `j` with `v_{ij} < max_{i'} v_{i'j}`. Then
`ρ (sup_{x*} Wel(x*) - Wel(x)) ≤ (ρ - 1) Σ_{i inefficient winner} Σ_j x_{ij} v_{ij}`. -/
theorem welfare_loss_le_inefficient_winners_value_ratio {N S : Type} [Fintype N] [Fintype S]
    [Nonempty N] (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hNR : I.NoReserve) (m : N → ℝ)
    (x : N → S → ℝ) (heq : I.IsEquilibrium m x) (ρ : ℝ) (hρ1 : 1 ≤ ρ)
    (hρ : ∀ i i' j, 0 < I.val i j → I.val i' j ≤ ρ * I.val i j) :
    ρ * (I.optAllocWelfare - I.welfare x) ≤
      (ρ - 1) * ∑ i, (if ∃ j, 0 < x i j ∧
          I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
        then ∑ j, x i j * I.val i j else 0) := by
  sorry

end AutobidInapprox
