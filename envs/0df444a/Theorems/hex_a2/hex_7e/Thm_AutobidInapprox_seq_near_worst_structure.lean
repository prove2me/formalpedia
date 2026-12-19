-- Prove2me | Theorems.hex_a2.hex_7e.Thm_AutobidInapprox_seq_near_worst_structure
-- name    : AutobidInapprox.seq_near_worst_structure
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:11:42.553518+00:00
-- url     : https://prove2.me/theorems/a27ee723-eb1a-5691-a559-03a0ddc818ec
-- title:
--   Structure of sequences with $\mathrm{OPT}\ge(2-\varepsilon)\overline{\mathrm{Wel}}_T$
-- statement:
--   This is the sequence analogue, under Definition 4.1, of the structure of near-worst equilibria.
--
--   Let $N$ be a finite nonempty set of autobidders and $S$ a finite set of items, with nonnegative values $v_{ij}\ge0$. Let $(m^{(t)},x^{(t)})_{t=1}^T$ be a second-price sequence satisfying the $\beta$-approximate time-average RoS constraints with $\beta\ge0$. Write $\overline{\mathrm{Wel}}_T$ and $\overline{\mathrm{Rev}}_T$ for the average welfare and revenue, and $\overline{\mathrm{Wel}}_{T,i}=\frac1T\sum_t\sum_jx^{(t)}_{ij}v_{ij}$ for the average welfare of $i$. Suppose that
--
--   $$
--   (2-\varepsilon)\,\overline{\mathrm{Wel}}_T\le\sup_{x^\ast}\mathrm{Wel}(x^\ast).
--   $$
--
--   Then:
--
--   1. the average revenue nearly equals the average welfare: $\overline{\mathrm{Rev}}_T\ge(1-\varepsilon)\,\overline{\mathrm{Wel}}_T$;
--   2. the autobidders that overbid in some round carry nearly all the welfare, up to the slack:
--   $$
--   \sum_{i:\ \exists t,\ m^{(t)}_i>1}\bigl(\overline{\mathrm{Wel}}_{T,i}+\beta\bigr)\ge(1-\varepsilon)\,\overline{\mathrm{Wel}}_T.
--   $$
--
--   For learning dynamics, a sequence whose welfare approaches half the optimum must therefore be one in which the auctioneer extracts nearly all the welfare as revenue, and in which nearly all the welfare goes to autobidders that inflate their bids.
--
--   **Formalization Note** The sequence is `IsSecondPriceSeq T β`. No sign condition on $\varepsilon$ is needed.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.1 (pp. 18-19) with Proposition 2.6 (p. 9) and its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Structure of near-worst autobidding sequences** (Definition 4.1, arXiv:2602.09110v1,
pp. 18-19, with the accounting of Proposition 2.6, p. 9, and Section A.1, p. 26). Let
`(m^{(t)}, x^{(t)})_{t=1}^T` be a second-price sequence satisfying the `β`-approximate time-average
RoS constraints with `β ≥ 0`, on an instance with nonnegative values, whose average welfare is within
`ε` of the worst case: `(2 - ε) (1/T) Σ_t Wel(x^{(t)}) ≤ sup_{x*} Wel(x*)`. Then
1. the average revenue is at least `(1 - ε)` times the average welfare;
2. summing `(1/T) Σ_t Σ_j x^{(t)}_{ij} v_{ij} + β` over the autobidders `i` with `m^{(t)}_i > 1` in
   some round gives at least `(1 - ε)` times the average welfare. -/
theorem seq_near_worst_structure {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (T : ℕ) (β : ℝ) (hβ : 0 ≤ β)
    (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (hseq : I.IsSecondPriceSeq T β m x) (ε : ℝ)
    (hnear : (2 - ε) * I.seqWelfare T x ≤ I.optAllocWelfare) :
    (1 - ε) * I.seqWelfare T x ≤ I.seqRevenue T m x ∧
    (1 - ε) * I.seqWelfare T x ≤
      ∑ i, (if ∃ t ∈ Finset.Icc 1 T, 1 < m t i
        then (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j + β else 0) := by
  sorry

end AutobidInapprox
