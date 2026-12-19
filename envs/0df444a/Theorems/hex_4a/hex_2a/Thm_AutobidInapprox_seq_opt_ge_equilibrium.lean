-- Prove2me | Theorems.hex_4a.hex_2a.Thm_AutobidInapprox_seq_opt_ge_equilibrium
-- name    : AutobidInapprox.seq_opt_ge_equilibrium
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:18:55.096228+00:00
-- url     : https://prove2.me/theorems/4a2a2e6d-7af9-5138-9987-65ec97a70746
-- title:
--   The optimal sequence revenue and welfare dominate every equilibrium
-- statement:
--   Let $I$ be an instance of parallel second-price auctions without reserve prices, with a nonempty set $N$ of autobidders, nonnegative values $v_{ij}\ge0$ and multiplier cap $M\ge1$. Fix $T\ge1$ and $\beta\ge0$. Let $\mathrm{OPT}^{\mathrm{Rev}}_T(\beta)$ and $\mathrm{OPT}^{\mathrm{Wel}}_T(\beta)$ be the optimal average revenue and welfare of second-price sequences of length $T$ satisfying the $\beta$-approximate time-average RoS constraints (Definition 4.1). Then for every autobidding equilibrium $(m,x)$ (Definition 2.1),
--
--   $$
--   \mathrm{Rev}(m,x)\le\mathrm{OPT}^{\mathrm{Rev}}_T(\beta),\qquad \mathrm{Wel}(x)\le\mathrm{OPT}^{\mathrm{Wel}}_T(\beta).
--   $$
--
--   So the optimum over second-price sequences, the benchmark of Theorems 4.5 and 4.9, is at least the optimum over autobidding equilibria. Hardness of approximating the sequence benchmark is therefore a statement about a benchmark at least as large as the equilibrium one. This is the comparison used in the completeness part of the proof of Theorem 4.5.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.1 (pp. 18-19); proof of Theorem 4.5 (p. 33)

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox
/-- **The sequence benchmark dominates the equilibrium benchmark** (Definition 4.1 and the proof of
Theorem 4.5, arXiv:2602.09110v1, pp. 18-20, 33). On an instance without reserve prices, with at least
one autobidder, nonnegative values and cap `M ≥ 1`, for every `T ≥ 1` and `β ≥ 0` the optimal average
revenue (resp. welfare) over second-price sequences of length `T` satisfying the `β`-approximate
time-average RoS constraints is at least the revenue (resp. welfare) of every autobidding
equilibrium. -/
theorem seq_opt_ge_equilibrium {N S : Type} [Fintype N] [Fintype S] [Nonempty N] (I : Instance N S)
    (hV : I.Valid) (hNR : I.NoReserve) (T : ℕ) (hT : 1 ≤ T) (β : ℝ) (hβ : 0 ≤ β)
    (m : N → ℝ) (x : N → S → ℝ) (heq : I.IsEquilibrium m x) :
    I.revenue m x ≤ sSup {r | ∃ m x, I.IsSecondPriceSeq T β m x ∧ r = I.seqRevenue T m x} ∧
      I.welfare x ≤ sSup {w | ∃ m x, I.IsSecondPriceSeq T β m x ∧ w = I.seqWelfare T x} := by
  sorry

end AutobidInapprox
