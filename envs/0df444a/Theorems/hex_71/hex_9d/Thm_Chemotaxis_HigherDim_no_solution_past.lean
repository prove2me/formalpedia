-- Prove2me | Theorems.hex_71.hex_9d.Thm_Chemotaxis_HigherDim_no_solution_past
-- name    : Chemotaxis.HigherDim.no_solution_past
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:56:40.167293+00:00
-- url     : https://prove2.me/theorems/719d7d90-1d82-5ebc-b3a3-48ea7f73f4f8
-- title:
--   A finite upper bound on classical solution lifetime with bounded density
-- statement:
--   Let $n$ be a positive integer and let $\Omega\subset\mathbb R^n$ be open, bounded, and connected, with a global defining function $\phi\in C^\infty(\mathbb R^n)$ such that $\Omega=\{x\mid\phi(x)<0\}$ and $\nabla\phi(x)\ne0$ wherever $\phi(x)=0$. Fix real parameters $\chi>0$ for chemotactic sensitivity, $0<m<1$ for the density exponent in the flux, $\alpha>0$ for the logistic damping exponent, $\beta\ge0$ for the sensitivity decay exponent, $\gamma>0$ for the signal production exponent, $\mu>0$ and $\nu>0$ for the signal decay and production rates, and $a\ge0$ and $b\ge0$ for the logistic growth and damping rates.
--
--   A positive classical solution with real endpoint $T$ consists of a density $u$ and signal $v$, both real-valued functions of real time and ambient position. The density is jointly continuous and strictly positive on $[0,T)\times\overline\Omega$, with $u(0,x)=u_0(x)$ for every $x\in\overline\Omega$. For each $0<t<T$, the density is twice continuously differentiable in space on $\overline\Omega$ and differentiable in time at every $x\in\overline\Omega$, with jointly continuous time derivative on $(0,T)\times\overline\Omega$. On $\partial\Omega$ it satisfies $D_{\overline\Omega}u(t,\cdot)(x)[\nabla\phi(x)]=0$, where $D_{\overline\Omega}$ denotes differentiation within the closure. At each such time, $v$ satisfies the prescribed signal problem for the density slice, and on $\Omega$ the density satisfies $\partial_tu=\Delta u-\chi\nabla\cdot(u^m\mathcal F[v])+u(a-bu^\alpha)$. Here $\mathcal F[v]$ is the prescribed chemotactic field of the signal, $\Delta$ is the spatial Laplacian, and $\nabla\cdot$ is spatial divergence.
--
--   1. There exist a globally twice continuously differentiable initial density $u_0\colon\mathbb R^n\to\mathbb R$ and real constants $\varepsilon>0$, $\tau>0$, and $M$. The initial density satisfies $u_0(x)\ge\varepsilon$ for every $x\in\mathbb R^n$ and $D_{\overline\Omega}u_0(x)[\nabla\phi(x)]=0$ for every $x\in\partial\Omega$.
--   2. For every real $T$ and every positive classical solution $(u,v)$ with that same datum on $[0,T)$, the same constants $\tau$ and $M$ give
--   $$
--   T\le\tau\quad\text{and}\quad u(t,x)\le M\qquad\text{for every }t\in[0,T)\text{ and }x\in\overline\Omega.
--   $$
--
--   The result rules out a positive classical solution extending beyond $\tau$ for the selected datum while imposing a common density upper bound on all its positive classical solutions. It does not assert that any such solution exists.
-- source:
--   Chemotaxis/HigherDim/Vanishing.lean, lines 277-466, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_9c.hex_2d.Def_Chemotaxis_HigherDim_Solution
import Mathlib

set_option maxSynthPendingDepth 3

open MeasureTheory Set Filter Topology Laplacian
open scoped Topology
open Chemotaxis
open Chemotaxis.HigherDim

theorem Chemotaxis.HigherDim.no_solution_past {n : ℕ} (hn : 0 < n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : IsSmoothBoundedDomain Ω φ)
    (P : Parameters) :
    ∃ (u₀ : EuclideanSpace ℝ (Fin n) → ℝ) (ε τ M : ℝ),
      ContDiff ℝ 2 u₀ ∧ 0 < ε ∧ (∀ x, ε ≤ u₀ x) ∧ NeumannBC Ω φ u₀ ∧ 0 < τ ∧
      ∀ (T : ℝ) (u v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ), IsSolution Ω φ P T u₀ u v →
        T ≤ τ ∧ ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, u t x ≤ M := by sorry
