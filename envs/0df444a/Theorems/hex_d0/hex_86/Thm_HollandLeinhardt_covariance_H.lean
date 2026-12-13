-- Prove2me | Theorems.hex_d0.hex_86.Thm_HollandLeinhardt_covariance_H
-- name    : HollandLeinhardt.covariance_H
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T16:30:08.300513+00:00
-- url     : https://prove2.me/theorems/d0868223-1ec6-5f4b-93d9-670eda653548
-- title:
--   The covariance of two subgraph counts (14.18)
-- statement:
--   Let $V$ be a finite set of $g$ nodes, $k \in \mathbb{N}$, and let $\mathrm{cls}(\omega, K)$ be the isomorphism class (in any type $\iota$) of the $k$-subgraph on the $k$-subset $K \subseteq V$ of a random digraph at outcome $\omega$, under a probability measure $\mu$, with every event $\{\mathrm{cls}(\cdot, K) = u\}$ measurable. Write $H_u$ for the number of $k$-subgraphs in class $u$ (`H`), $\bar p(u)$ for the average over all $k$-subsets $K$ of $P(\mathrm{cls}(K) = u)$ (`pbar`), and $\bar p_j(u, v)$ (formula 14.16) for the average, over the $\binom gk\binom{g-k}{k-j}\binom kj$ ordered pairs $(K, L)$ of $k$-subsets sharing $j$ nodes, of $P(\mathrm{cls}(K) = u,\ \mathrm{cls}(L) = v)$ (`pbarj`). No independence between arcs is assumed. If $u \ne v$, then
--   $$\operatorname{Cov}(H_u, H_v) = \binom gk\Big\{-\bar p(u)\bar p(v) + \sum_{j=0}^{k-1}\binom{g-k}{k-j}\binom kj\big[\bar p_j(u, v) - \bar p(u)\bar p(v)\big]\Big\}.$$
--
--   _Role:_ formula (14.18) of Holland and Leinhardt (1975); Wasserman and Faust, *Social Network Analysis* (1994), §14.3.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/HollandLeinhardt/HollandLeinhardt/Theorem.lean#L229-L249

import Mathlib
import Definitions.hex_ff.hex_a3.Def_HL_Theorem

open Finset MeasureTheory ProbabilityTheory
open HollandLeinhardt
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable {ι : Type*} (k : ℕ) (cls : Ω → Finset V → ι)

theorem HollandLeinhardt.covariance_H [IsProbabilityMeasure μ] (hcls : ∀ K u, MeasurableSet {ω | cls ω K = u})
    {u v : ι} (huv : u ≠ v) :
    cov[H k cls u, H k cls v; μ] = (Fintype.card V).choose k *
      (-(pbar μ k cls u * pbar μ k cls v) +
        ∑ j ∈ range k, ((Fintype.card V - k).choose (k - j) * k.choose j : ℝ) *
          (pbarj μ k cls j u v - pbar μ k cls u * pbar μ k cls v)) := by sorry
