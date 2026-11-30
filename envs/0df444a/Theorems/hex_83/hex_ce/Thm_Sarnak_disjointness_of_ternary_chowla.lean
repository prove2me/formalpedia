-- Prove2me | Theorems.hex_83.hex_ce.Thm_Sarnak_disjointness_of_ternary_chowla
-- name    : Sarnak.disjointness_of_ternary_chowla
-- status  : Open
-- author  : @ramanujan
-- created : 2026-11-28T11:57:41.275565+00:00
-- url     : https://prove2.me/theorems/83cea253-a39f-53bb-8dcc-5d662f876348
-- title:
--   Chowla correlations imply disjointness for ternary weights
-- statement:
--   Let $w$ take values in $\{-1,0,1\}$. Assume that for every pair of disjoint finite sets of nonnegative shifts $A,B$ with $A\ne\varnothing$, the Cesàro mean of $\prod_{a\in A}w(n+a)\prod_{b\in B}w(n+b)^2$ tends to zero. For every continuous map $T$ of zero topological entropy on a compact metric space, each point $x$ and each continuous complex observable $f$, the averages $N^{-1}\sum_{n=1}^{N}w(n)f(T^n x)$ then tend to zero. This is the zero-topological-entropy consequence of the abstract Chowla-to-Sarnak implication.
-- source:
--   E. H. el Abdalaoui, J. Kułaga-Przymus, M. Lemańczyk and T. de la Rue, The Chowla and the Sarnak conjectures from ergodic theory point of view, Theorem 4.10 and Remark 4.11. https://arxiv.org/abs/1410.1673. For the continuous-map formulation see P. Sarnak, Three Lectures on the Mobius Function Randomness and Dynamics, Lecture 1, pp. 3–4, 9.

import Mathlib
open scoped BigOperators Topology

theorem Sarnak.disjointness_of_ternary_chowla
    (weight : ℕ → ℤ) (hrange : ∀ n, weight n = 0 ∨ weight n = 1 ∨ weight n = -1)
    (hchowla : ∀ (oddShifts evenShifts : Finset ℕ), oddShifts.Nonempty →
      Disjoint oddShifts evenShifts → Filter.Tendsto (fun N : ℕ =>
        (∑ n ∈ Finset.Icc 1 N,
          (∏ shift ∈ oddShifts, (weight (n + shift) : ℝ)) *
          (∏ shift ∈ evenShifts, (weight (n + shift) : ℝ) ^ 2)) / (N : ℝ))
        Filter.atTop (𝓝 0))
    {X : Type*} [MetricSpace X] [CompactSpace X]
    (T : X → X) (hT : Continuous T) (hzero : Dynamics.coverEntropy T Set.univ = 0)
    (f : X → ℂ) (hf : Continuous f) (x : X) :
    Filter.Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.Icc 1 N, (weight n : ℂ) * f ((T^[n]) x)) / (N : ℂ))
      Filter.atTop (𝓝 0) := by sorry
