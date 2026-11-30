-- Prove2me | Theorems.hex_70.hex_bb.Thm_StudentTeacher976_Adaptivity_qualitative_least_monotone_size_conversion
-- name    : StudentTeacher976.Adaptivity.qualitative_least_monotone_size_conversion
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T07:16:22.722196+00:00
-- url     : https://prove2.me/theorems/70bb6fed-40fc-59f9-b48c-e4f80b851096
-- title:
--   Least monotone exact size conversion under qualitative sublinearity
-- statement:
--   Let $g:\mathbb N\to\mathbb N$ be nondecreasing, with $g(m)\ge1$ for every $m>0$, and suppose
--
--   $$g(m)/m\longrightarrow0.$$
--
--   There is a function $p:\mathbb N\to\mathbb N$, with $p(0)=1$ and $p(n)\ge1$ for all $n$, such that $p$ is nondecreasing and $n\mapsto n p(n)$ is strictly increasing. For each $n>0$, $p(n)$ is the least positive solution of
--
--   $$p(n)=g(n p(n)),$$
--
--   and it satisfies $g(n)\le p(n)$. If $g$ eventually grows beyond each fixed constant, then so does $p$.
--
--   This is the order-theoretic part of Appendix A's exact size conversion, under qualitative sublinearity. A power-law rate and a polynomial-time realization are unnecessary for these properties; they supply the separate quantitative and computational conclusions.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3 p19 and Appendix A pp39–40, equations m=n*p(n), p(n)=g(m), monotone discrete zero crossing and sublinear ratio convergence. Derived least-root selection, order preservation, strict growth of raw sizes and transfer of eventual unboundedness under qualitative sublinearity.

import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.Basic
set_option autoImplicit false
open Filter
open scoped Topology

theorem StudentTeacher976.Adaptivity.qualitative_least_monotone_size_conversion (g : ℕ → ℕ) (hg : Monotone g)
    (hpos : ∀ m : ℕ, 0 < m → 1 ≤ g m)
    (hsub : Tendsto (fun m : ℕ => (g m : ℝ)/(m : ℝ)) atTop (𝓝 0)) :
    ∃ p : ℕ → ℕ, p 0 = 1 ∧ (∀ n, 1 ≤ p n) ∧ Monotone p ∧
      StrictMono (fun n => n*p n) ∧
      (∀ n : ℕ, 0 < n → g n ≤ p n ∧ p n = g (n*p n) ∧
        ∀ k : ℕ, 0 < k → k = g (n*k) → p n ≤ k) ∧
      ((∀ K : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → K ≤ g n) →
        ∀ K : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → K ≤ p n) := by sorry
