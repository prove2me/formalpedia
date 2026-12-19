-- Prove2me | Theorems.hex_cd.hex_be.Thm_AutobidInapprox_seq_welfare_loss_le_inefficient_winners_value_ratio
-- name    : AutobidInapprox.seq_welfare_loss_le_inefficient_winners_value_ratio
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:44:25.075565+00:00
-- url     : https://prove2.me/theorems/cdbe9b97-9bd0-565b-a0ee-117774dd8abc
-- title:
--   Sequences: $\rho(\mathrm{OPT}-\overline{\mathrm{Wel}}_T)\le(\rho-1)\sum_{i\in W}(\overline{\mathrm{Wel}}_{T,i}+\beta)$
-- statement:
--   This is the value-ratio form of the inefficient-winner welfare-loss bound for autobidding sequences (Definition 4.1).
--
--   Consider an instance with a finite nonempty set $N$ of autobidders, a finite set $S$ of items and nonnegative values $v_{ij}\ge0$, whose positive values on each item differ by a factor at most $\rho\ge1$: $v_{i'j}\le\rho\,v_{ij}$ whenever $v_{ij}>0$. Let $v^\star_j=\max_{i'}v_{i'j}$. Let $(m^{(t)},x^{(t)})_{t=1}^T$ be a second-price sequence satisfying the $\beta$-approximate time-average RoS constraints. Call $i$ an **inefficient winner** if $x^{(t)}_{ij}>0$ for some round $t\in\{1,\dots,T\}$ and some item $j$ with $v_{ij}<v^\star_j$, and let $W$ be the set of inefficient winners. Then
--
--   $$
--   \rho\Bigl(\sup_{x^\ast}\mathrm{Wel}(x^\ast)-\frac1T\sum_{t=1}^T\mathrm{Wel}(x^{(t)})\Bigr)\;\le\;(\rho-1)\sum_{i\in W}\Bigl(\frac1T\sum_{t=1}^T\sum_{j\in S}x^{(t)}_{ij}v_{ij}+\beta\Bigr).
--   $$
--
--   This bound does not depend on the cap $M$. When values are nearly uniform ($\rho$ close to $1$), it forces any learning dynamic satisfying the time-average RoS constraints to be nearly optimal, up to the slack $\beta$.
--
--   **Formalization Note** The value-ratio condition is `∀ i i' j, 0 < v i j → v i' j ≤ ρ * v i j`. A winner with zero value cannot win inefficiently, because it would then hold a top bid of $0$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.1 (pp. 18-19) with Proposition 2.6 (p. 9) and its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Value-ratio inefficient-winner bound for sequences** (Definition 4.1, arXiv:2602.09110v1,
pp. 18-19, with the accounting of Proposition 2.6, p. 9, and Section A.1, p. 26). Let
`(m^{(t)}, x^{(t)})_{t=1}^T` be a second-price sequence satisfying the `β`-approximate time-average
RoS constraints on an instance with nonnegative values whose positive values on each item differ by a
factor at most `ρ ≥ 1` (`v_{i'j} ≤ ρ v_{ij}` whenever `v_{ij} > 0`). Call `i` an *inefficient
winner* if `x^{(t)}_{ij} > 0` for some round `t ∈ [T]` and item `j` with `v_{ij} < max_{i'} v_{i'j}`.
Then `ρ (sup_{x*} Wel(x*) - (1/T) Σ_t Wel(x^{(t)}))` is at most `ρ - 1` times the sum, over the
inefficient winners `i`, of `(1/T) Σ_t Σ_j x^{(t)}_{ij} v_{ij} + β`. -/
theorem seq_welfare_loss_le_inefficient_winners_value_ratio {N S : Type} [Fintype N] [Fintype S]
    [Nonempty N] (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (T : ℕ) (β : ℝ)
    (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (hseq : I.IsSecondPriceSeq T β m x) (ρ : ℝ)
    (hρ1 : 1 ≤ ρ) (hρ : ∀ i i' j, 0 < I.val i j → I.val i' j ≤ ρ * I.val i j) :
    ρ * (I.optAllocWelfare - I.seqWelfare T x) ≤
      (ρ - 1) * ∑ i, (if ∃ t ∈ Finset.Icc 1 T, ∃ j, 0 < x t i j ∧
          I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
        then (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j + β else 0) := by
  sorry

end AutobidInapprox
