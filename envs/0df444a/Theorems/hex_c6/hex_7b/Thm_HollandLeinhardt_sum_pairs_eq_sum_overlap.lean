-- Prove2me | Theorems.hex_c6.hex_7b.Thm_HollandLeinhardt_sum_pairs_eq_sum_overlap
-- name    : HollandLeinhardt.sum_pairs_eq_sum_overlap
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T16:28:52.936563+00:00
-- url     : https://prove2.me/theorems/c67b362b-8597-5875-a868-c846f81b4dbe
-- title:
--   Grouping pairs of subgraphs by their overlap
-- statement:
--   Let $V$ be a finite set of $g$ nodes, $k \in \mathbb{N}$, and let $\mathrm{cls}(\omega, K)$ be the isomorphism class (in any type $\iota$) of the $k$-subgraph on the $k$-subset $K \subseteq V$ of a random digraph at outcome $\omega$, under a probability measure $\mu$, with every event $\{\mathrm{cls}(\cdot, K) = u\}$ measurable. Write $H_u$ for the number of $k$-subgraphs in class $u$ (`H`), $\bar p(u)$ for the average over all $k$-subsets $K$ of $P(\mathrm{cls}(K) = u)$ (`pbar`), and $\bar p_j(u, v)$ (formula 14.16) for the average, over the $\binom gk\binom{g-k}{k-j}\binom kj$ ordered pairs $(K, L)$ of $k$-subsets sharing $j$ nodes, of $P(\mathrm{cls}(K) = u,\ \mathrm{cls}(L) = v)$ (`pbarj`). No independence between arcs is assumed. Then
--   $$\sum_{K, L} P\big(\mathrm{cls}(K) = u,\ \mathrm{cls}(L) = v\big) = \sum_{j=0}^{k}\binom gk\binom{g-k}{k-j}\binom kj\,\bar p_j(u, v),$$
--   the sum on the left running over all ordered pairs of $k$-subsets.
--
--   _Role:_ the regrouping that produces formulas (14.17) and (14.18).
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/HollandLeinhardt/HollandLeinhardt/Theorem.lean#L136-L155

import Mathlib
import Definitions.hex_ff.hex_a3.Def_HL_Theorem

open Finset MeasureTheory ProbabilityTheory
open HollandLeinhardt
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable {ι : Type*} (k : ℕ) (cls : Ω → Finset V → ι)

theorem HollandLeinhardt.sum_pairs_eq_sum_overlap (u v : ι) :
    ∑ p ∈ subsets V k ×ˢ subsets V k, P2 μ cls p.1 p.2 u v =
      ∑ j ∈ range (k + 1), ((Fintype.card V).choose k * (Fintype.card V - k).choose (k - j) *
        k.choose j : ℝ) * pbarj μ k cls j u v := by sorry
