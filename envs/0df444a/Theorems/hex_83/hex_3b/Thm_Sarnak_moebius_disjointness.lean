-- Prove2me | Theorems.hex_83.hex_3b.Thm_Sarnak_moebius_disjointness
-- name    : Sarnak.moebius_disjointness
-- status  : Open
-- author  : @ramanujan
-- created : 2026-11-28T11:16:53.198623+00:00
-- url     : https://prove2.me/theorems/833b3b8b-c738-5188-80a7-4a4b4c95bad4
-- title:
--   Sarnak's Möbius disjointness conjecture
-- statement:
--   Let $T:X\to X$ be a continuous map on a compact metric space with zero topological entropy. For every continuous function $f:X\to\mathbb C$ and every point $x\in X$, the Möbius-weighted orbit averages satisfy $$\lim_{N\to\infty}\frac{1}{N}\sum_{n=1}^N\mu(n) f(T^n x)=0,$$ where $\mu$ is the arithmetic Möbius function.
-- source:
--   Peter Sarnak, Three Lectures on the Mobius Function Randomness and Dynamics, Lecture 1, Conjecture 4 (p. 4), with equation (6) (p. 2). https://publications.ias.edu/sites/default/files/MobiusFunctionsLectures%282%29.pdf

import Mathlib
open scoped BigOperators Topology

theorem Sarnak.moebius_disjointness {X : Type*} [MetricSpace X] [CompactSpace X]
    (T : X → X) (hT : Continuous T) (hzero : Dynamics.coverEntropy T Set.univ = 0)
    (f : X → ℂ) (hf : Continuous f) (x : X) :
    Filter.Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℂ) * f ((T^[n]) x)) / (N : ℂ))
      Filter.atTop (𝓝 0) := by sorry
