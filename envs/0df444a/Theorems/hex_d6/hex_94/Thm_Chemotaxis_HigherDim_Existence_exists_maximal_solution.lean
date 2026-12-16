-- Prove2me | Theorems.hex_d6.hex_94.Thm_Chemotaxis_HigherDim_Existence_exists_maximal_solution
-- name    : Chemotaxis.HigherDim.Existence.exists_maximal_solution
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:04:46.335012+00:00
-- url     : https://prove2.me/theorems/d694ab53-3a02-5a20-aa5c-09d8b03482d9
-- title:
--   Existence of a maximal classical chemotaxis solution
-- statement:
--   Let $n\geq 1$ be an integer and let $\Omega\subset\mathbb R^n$ be a bounded, open, connected domain with smooth boundary. Assume that a globally defined smooth real-valued function $\phi$ satisfies $\Omega=\{x\in\mathbb R^n\mid\phi(x)<0\}$ and that its spatial gradient $\nabla\phi(x)$ is nonzero at every point where $\phi(x)=0$. The boundary conditions use the outward unit normal $\nabla\phi(x)/|\nabla\phi(x)|$ at $x\in\partial\Omega$, where $|\cdot|$ is the Euclidean norm. Let the real-valued initial density $u_0$ on $\mathbb R^n$ be continuous on the closure $\overline\Omega$ and assume that there is a real $\delta>0$ such that $u_0(x)\geq\delta$ for every $x\in\overline\Omega$.
--
--   The real system parameters are the chemotactic sensitivity $\chi>0$, the density exponent $0<m<1$ in the chemotactic flux, the logistic damping exponent $\alpha>0$, the sensitivity decay exponent $\beta\geq 0$, the density exponent $\gamma>0$ in signal production, the signal decay rate $\mu>0$, the signal production rate $\nu>0$, the logistic growth rate $a\geq 0$, and the logistic damping rate $b\geq 0$.
--
--   For a real horizon $T>0$, let $\mathcal C(T,u,v)$ mean that the density $u$ and signal $v$ form a classical solution on that horizon for the stated domain and parameters, with initial density $u_0$ and the prescribed boundary conditions. The two fields are real-valued functions of real time and the ambient spatial variable in $\mathbb R^n$. Let $\mathcal A(T,u)$ denote the system's terminal-time alternative for the density at a finite terminal time $T$. There exists a pair $(u,v)$ such that
--
--   $$
--   \Bigl[\exists T_{\max}\in\mathbb R\,\bigl(T_{\max}>0\land\mathcal C(T_{\max},u,v)\land\mathcal A(T_{\max},u)\bigr)\Bigr]
--   \lor
--   \Bigl[\forall T\in\mathbb R\,\bigl(T>0\Rightarrow\mathcal C(T,u,v)\bigr)\Bigr].
--   $$
--
--   1. In the finite-lifetime case, $T_{\max}$ is the positive lifetime of the classical solution and the density satisfies the terminal-time alternative there.
--   2. In the global case, one and the same pair is a classical solution on every finite positive horizon.
--
--   This result provides a maximal continuation from the given initial density. It separates the finite-lifetime case, which carries a terminal condition on the density, from the global case, which requires a single pair valid on all finite positive horizons.
-- source:
--   Chemotaxis/HigherDim/Existence/MaximalSolutionContinuation.lean, lines 277-293, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_a9.hex_c1.Def_Chemotaxis_HigherDim_Existence_MaximalSolutionContinuation
import Mathlib

set_option maxSynthPendingDepth 3

open MeasureTheory Set Filter Topology
open Chemotaxis
open Chemotaxis.HigherDim
open Chemotaxis.HigherDim.Existence
variable {n : ℕ} {Ω : Set (E n)} {φ : Scalar n}

theorem Chemotaxis.HigherDim.Existence.exists_maximal_solution
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (P : Parameters) (u₀ : Scalar n)
    (hcont : ContinuousOn u₀ (closure Ω))
    (hpos : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ closure Ω, δ ≤ u₀ x) :
    Nonempty (MaximalSolution Ω φ P u₀) := by sorry
