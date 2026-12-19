-- Prove2me | Theorems.hex_9a.hex_58.Thm_AutobidInapprox_seq_optimal_iff_top_winners
-- name    : AutobidInapprox.seq_optimal_iff_top_winners
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T09:49:26.352292+00:00
-- url     : https://prove2.me/theorems/9a58e1db-6efa-5cae-adc9-c083a739899a
-- title:
--   A sequence is welfare-optimal iff only top-value autobidders win
-- statement:
--   This is the equality case of the sequence welfare-loss identity, in the setting of Definition 4.1 and Proposition 2.6.
--
--   Fix an instance with a finite, nonempty set $N$ of autobidders and a finite set $S$ of items, where autobidder $i$ values item $j$ at $v_{ij}\ge 0$. For each item, let $v^\star_j=\max_{i\in N} v_{ij}$ be its top value. Let $T\ge 1$, and let $x^{(1)},\dots,x^{(T)}$ be a sequence of fractional allocations, so that $x^{(t)}_{ij}\ge 0$ and $\sum_i x^{(t)}_{ij}\le 1$. The average welfare of the sequence is
--
--   $$
--   \overline{\mathrm{Wel}}(x)=\frac1T\sum_{t=1}^T\sum_{j\in S}\sum_{i\in N}x^{(t)}_{ij}\,v_{ij}.
--   $$
--
--   Let $\mathrm{OPT}=\sup_{x^\ast}\mathrm{Wel}(x^\ast)$ be the optimal welfare over a single allocation. Then
--
--   $$
--   \overline{\mathrm{Wel}}(x)=\mathrm{OPT}
--   \iff
--   \forall t\in\{1,\dots,T\},\ \forall i,j:\ x^{(t)}_{ij}>0\ \Rightarrow\ v_{ij}=v^\star_j .
--   $$
--
--   In words, a sequence attains optimal average welfare exactly when, in every round, only autobidders holding an item's top value ever receive a positive share of that item. In particular, every unit of welfare loss in a sequential hard instance (Theorem 4.9) comes from rounds in which some lower-value autobidder wins part of an item.
--
--   **Formalization Note** The sequence welfare is `Instance.seqWelfare`, OPT is `Instance.optAllocWelfare`, and $v^\star_j$ is `Finset.sup'` over the autobidders. The condition $\sum_i x^{(t)}_{ij}\le 1$ (rather than equality) is the platform's `IsAllocation`, so unallocated mass also counts as loss.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.1 (pp. 18-19, welfare of a sequence) with the welfare accounting of Proposition 2.6 (p. 9) / Section A.1 (p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- **A sequence has optimal average welfare iff only top-value autobidders ever win** (the welfare of
a sequence, Definition 4.1 and p. 19 of arXiv:2602.09110v1, with the accounting of Proposition 2.6,
Section A.1, p. 26). On any instance with at least one autobidder, if `T ≥ 1` and every round
`x^{(t)}` is an allocation, then `(1/T) Σ_t Wel(x^{(t)}) = sup_{x*} Wel(x*)` if and only if in every
round `t`, every autobidder receiving a positive share of an item values it at the item's top value. -/
theorem seq_optimal_iff_top_winners {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (T : ℕ) (hT : 1 ≤ T) (x : ℕ → N → S → ℝ)
    (hx : ∀ t ∈ Finset.Icc 1 T, IsAllocation (x t)) :
    I.seqWelfare T x = I.optAllocWelfare ↔
      ∀ t ∈ Finset.Icc 1 T, ∀ i j, 0 < x t i j →
        I.val i j = Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j) := by
  sorry

end AutobidInapprox
