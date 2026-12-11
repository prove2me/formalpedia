-- Prove2me | Theorems.hex_59.hex_2d.Thm_FiniteEnergyPlane_false_of_circleLoops_concentrate
-- name    : FiniteEnergyPlane.false_of_circleLoops_concentrate
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-10T20:26:56.265462+00:00
-- url     : https://prove2.me/theorems/592d3935-730e-57bf-aef9-97de907b1d2e
-- title:
--   Normalized injective loops on the circle cannot wrap around the circle on arcs of vanishing length
-- statement:
--   Let $\gamma_k:\mathbb{R}\to S^1\subset\mathbb{C}$ $(k\in\mathbb{N})$ be continuous and $1$-periodic, injective on $[0,1)$, with
--   $$\gamma_k(0)=q_1,\qquad \gamma_k(\tfrac14)=q_2,\qquad \gamma_k(\tfrac12)=q_3$$
--   for three distinct points $q_1,q_2,q_3$. Let $\tau_k:\mathbb{R}\to\mathbb{R}$ be continuous, with $\sup_{|x|\le L}|\tau_k(x)-\tau_k(0)|\to0$ for every $L$. Let $g:\mathbb{R}\to S^1$ be continuous and locally injective, and suppose there is $y_0$ such that every point of $S^1\setminus\{y_0\}$ is a value of $g$. If $\gamma_k\circ\tau_k\to g$ uniformly on $[-L,L]$ for every $L$, we obtain a contradiction.
--
--   Role: a uniform obstruction for normalized families of circle loops: in the limit they cannot sweep the whole circle over parameter intervals of length tending to zero.
--
--   **Formalization Note** The conclusion is `False`. Injectivity is `InjOn (γ k) (Ico 0 1)`, local injectivity of $g$ is `∀ x, ∃ ε > 0, InjOn g (ball x ε)`, and the convergence is `TendstoUniformlyOn (fun k x => γ k (τ k x)) g atTop (Icc (-L) L)` for every `L`.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, A characterisation of the tight three-sphere, Duke Math. J. 81 (1995), proof of Theorem 2.1, (35)

import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Calculus.ContDiff.Defs

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

/-- Loops on the unit circle cannot cover a full turn on shrinking arcs while staying normalized. Let
`γ k` be continuous `1`-periodic loops on the unit circle, injective on `[0, 1)`, with
`γ k 0 = q₁`, `γ k (1/4) = q₂`, `γ k (1/2) = q₃` for distinct `q₁, q₂, q₃`. Let `τ k : ℝ → ℝ` be continuous
with `τ k x - τ k 0 → 0` uniformly on every compact interval, and suppose `γ k ∘ τ k → g` uniformly on
compact intervals, where `g` is continuous, circle-valued, locally injective, and attains every point
of the circle except possibly one. This is impossible. -/
theorem false_of_circleLoops_concentrate (γ : ℕ → ℝ → ℂ) (hγc : ∀ k, Continuous (γ k))
    (hγ1 : ∀ k t, ‖γ k t‖ = 1) (hγp : ∀ k, Function.Periodic (γ k) 1)
    (hγi : ∀ k, InjOn (γ k) (Ico 0 1)) (q₁ q₂ q₃ : ℂ) (h₁₂ : q₁ ≠ q₂) (h₂₃ : q₂ ≠ q₃)
    (h₁₃ : q₁ ≠ q₃) (hq₁ : ∀ k, γ k 0 = q₁) (hq₂ : ∀ k, γ k (1 / 4) = q₂)
    (hq₃ : ∀ k, γ k (1 / 2) = q₃) (τ : ℕ → ℝ → ℝ) (hτc : ∀ k, Continuous (τ k))
    (hτ : ∀ L δ : ℝ, 0 < δ → ∀ᶠ k in atTop, ∀ x ∈ Icc (-L) L, |τ k x - τ k 0| < δ)
    (g : ℝ → ℂ) (hg : Continuous g) (hg1 : ∀ x, ‖g x‖ = 1)
    (hgl : ∀ x, ∃ ε > 0, InjOn g (ball x ε)) (y₀ : ℂ)
    (hgs : ∀ y : ℂ, ‖y‖ = 1 → y ≠ y₀ → ∃ x, g x = y)
    (hconv : ∀ L : ℝ, TendstoUniformlyOn (fun k x => γ k (τ k x)) g atTop (Icc (-L) L)) :
    False := by
  sorry

end FiniteEnergyPlane
