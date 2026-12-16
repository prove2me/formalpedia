-- Prove2me | Theorems.hex_83.hex_4e.Thm_Chemotaxis_Paper1_exists_leftHalfLineSlab_approx_max_deriv_data
-- name    : Chemotaxis.Paper1.exists_leftHalfLineSlab_approx_max_deriv_data
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:54:04.134848+00:00
-- url     : https://prove2.me/theorems/834ebbf5-f75a-5514-8b5d-4f472cf1fd74
-- title:
--   Conditional derivative estimates at an approximate maximum on a left half-line slab
-- statement:
--   Let $u(t,x)$ be a jointly continuous real-valued function on $\mathbb R^2$, where $t$ is time and $x$ is space. Fix a real terminal time $T>0$ and a real right endpoint $z_0$. On the closed slab $[0,T]\times(-\infty,z_0]$, assume $u(t,x)\le A$ for a real upper bound $A$. Assume also that $u(0,x)\le C$ for every $x\le z_0$ and $u(t,z_0)\le C$ for every $t\in[0,T]$, where $C$ is a real bound on the initial and right boundary values. Let $S$ be the supremum of $u$ on the closed slab. For real tolerances $\delta>0$ and $\rho>0$, the result is conditional on $C+2\delta<S$. Assume that the time derivative $u_t$ and the first and second spatial derivatives $u_x$ and $u_{xx}$ exist at every $t\in(0,T]$ and every $x\in\mathbb R$ as ordinary derivatives of the corresponding one-variable functions.
--
--   There exist $t\in(0,T]$ and $x<z_0$ at which all four estimates hold
--   $$
--   u(t,x)>S-2\delta,\qquad u_t(t,x)\ge0,\qquad |u_x(t,x)|<\rho,\qquad u_{xx}(t,x)<\rho.
--   $$
--
--   1. The value is within $2\delta$ of the slab supremum.
--   2. The time derivative is nonnegative.
--   3. The first spatial derivative has magnitude strictly less than $\rho$.
--   4. The second spatial derivative has the one-sided upper bound $\rho$, with strict inequality.
--
--   The result supplies a point for testing a differential inequality near a spatial supremum that need not be attained. The point lies away from the initial time and the finite spatial boundary, while the terminal time remains admissible.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityHalfLineMaximumNatural.lean, lines 104-347, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_8f.hex_8a.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityHalfLineMaximumNatural
import Mathlib

set_option maxSynthPendingDepth 3

open Filter Topology MeasureTheory Real Set
open Chemotaxis
open Chemotaxis.Paper1

theorem Chemotaxis.Paper1.exists_leftHalfLineSlab_approx_max_deriv_data
    {T z₀ C A delta rho : ℝ} {u : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hdelta : 0 < delta) (hrho : 0 < rho)
    (hcont : Continuous (fun q : ℝ × ℝ => u q.1 q.2))
    (hupper : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ Set.Iic z₀,
      u t x ≤ A)
    (hinit : ∀ x ∈ Set.Iic z₀, u 0 x ≤ C)
    (hboundary : ∀ t ∈ Set.Icc (0 : ℝ) T, u t z₀ ≤ C)
    (hgap : C + 2 * delta < leftHalfLineSlabSup T z₀ u)
    (htime : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun s : ℝ => u s x)
        (deriv (fun s : ℝ => u s x) t) t)
    (hspace1 : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun y : ℝ => u t y)
        (deriv (fun y : ℝ => u t y) x) x)
    (hspace2 : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun y : ℝ => deriv (fun z : ℝ => u t z) y)
        (deriv (fun y : ℝ => deriv (fun z : ℝ => u t z) y) x) x) :
    ∃ t ∈ Set.Ioc (0 : ℝ) T, ∃ x ∈ Set.Iio z₀,
      leftHalfLineSlabSup T z₀ u - 2 * delta < u t x ∧
        0 ≤ deriv (fun s : ℝ => u s x) t ∧
        |deriv (fun y : ℝ => u t y) x| < rho ∧
        deriv (fun y : ℝ => deriv (fun z : ℝ => u t z) y) x < rho := by sorry
