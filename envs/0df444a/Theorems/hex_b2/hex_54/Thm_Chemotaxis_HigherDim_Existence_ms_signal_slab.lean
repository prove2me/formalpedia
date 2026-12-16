-- Prove2me | Theorems.hex_b2.hex_54.Thm_Chemotaxis_HigherDim_Existence_ms_signal_slab
-- name    : Chemotaxis.HigherDim.Existence.ms_signal_slab
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:15:09.563827+00:00
-- url     : https://prove2.me/theorems/b254e0d7-137e-5d2d-881d-f88bbd01095c
-- title:
--   Conditional spatial regularity of the signal on a positive-time slab
-- statement:
--   Let $n$ be a positive integer and let $\Omega\subseteq\mathbb R^n$ be a bounded, connected open set with a global smooth defining function $\phi$ satisfying $\Omega=\{x\mid\phi(x)<0\}$ and $\nabla\phi(x)\ne0$ whenever $\phi(x)=0$. Let $X=C_b(\overline\Omega)$ be the Banach space of bounded continuous real functions on the closure with the supremum norm. Fix a Neumann heat family $H(t)$ of bounded linear operators on $X$, with a bounded operator derivative at positive times and the heat-equation, homogeneous Neumann boundary, continuity, and order properties.
--
--   The real system parameters are the chemotactic sensitivity $\chi>0$, flux density exponent $0<m<1$, logistic damping exponent $\alpha>0$, sensitivity decay exponent $\beta\ge0$, signal production exponent $\gamma>0$, signal decay and production rates $\mu>0$ and $\nu>0$, and logistic growth and damping rates $a_{\mathrm{log}}\ge0$ and $b_{\mathrm{log}}\ge0$. Let $F$ denote the associated nonlinear chemotactic and logistic forcing map. The conclusion is conditional on a positive mild density solution $U$ on $[0,T)$ with initial datum $f\in X$, and on real slab endpoints $a,b$ with $0<a<b<T$. Here $T$ is the real lifespan. The mild solution satisfies $U(0)=f$ and is continuous in $X$ and strictly positive on the closure throughout $[0,T)$. Its positive-time slices are continuously differentiable up to the boundary and continuous in time in the spatial $C^1$ norm. For each real $R$ with $0<R<T$, there is a real $A_R\ge0$ with $\sqrt t\,\lVert\nabla U(t)\rVert_\infty\le A_R$ for every $t\in(0,R]$, where the norm is the spatial supremum on the closure. It satisfies $U(t)=H(t)f+\int_{(0,t)}H(t-s)F(U(s))\,ds$ for every $t\in[0,T)$, with $s$ the integration time.
--
--   Define the signal profile $v(t)=\nu R_\mu^H(U(t)^\gamma)$ on $\overline\Omega$, where $R_\mu^H$ is the heat resolvent at the decay rate $\mu$. The power is pointwise and agrees with the power of the positive part because $U$ is positive on the slab.
--
--   1. Every $v(t)$ with $t\in[a,b]$ is spatially $C^2$ up to the boundary. The path is continuous in the spatial $C^2$ norm, so $\lVert v(s)-v(t)\rVert_{C^2(\overline\Omega)}\to0$ as $s\to t$ within $[a,b]$ for every $t\in[a,b]$.
--   2. At each $t\in[a,b]$, the signal is a classical solution of the elliptic equation with homogeneous Neumann boundary condition.
--
--   $$
--   \begin{aligned}
--   \Delta v(t,x)-\mu v(t,x)+\nu U(t,x)^\gamma&=0 &&\text{for }x\in\Omega,\\
--   \partial_{\mathbf n}v(t,x)&=0 &&\text{for }x\in\partial\Omega.
--   \end{aligned}
--   $$
--
--   Here $x$ denotes the spatial point, $\Delta$ is the spatial Laplacian, and $\partial_{\mathbf n}$ is differentiation along the outward normal determined by $\phi$ on the boundary $\partial\Omega$.
--
--   The result identifies the resolvent-defined signal with a classical Neumann signal at every time in the slab and gives continuity in the norm that controls its spatial derivatives through order two.
-- source:
--   Chemotaxis/HigherDim/Existence/MildSolution.lean, lines 632-749, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_84.hex_e1.Def_Chemotaxis_HigherDim_Existence_MildClass
import Mathlib

set_option maxSynthPendingDepth 3

open Set Filter Topology MeasureTheory Laplacian
open scoped ContDiff BigOperators
open Chemotaxis
open Chemotaxis.HigherDim
open Chemotaxis.HigherDim.Existence
variable {n : ℕ} {Ω : Set (E n)} {φ : Scalar n}

theorem Chemotaxis.HigherDim.Existence.ms_signal_slab (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    {T a b : ℝ} {f : KFun Ω} {U : ℝ → KFun Ω}
    (hU : IsMildSolution H P T f U)
    (ha : 0 < a) (hab : a < b) (hbT : b < T) :
    C2TimeContinuous Ω (Icc a b) (fun t => signalValue H P (U t)) ∧
      ∀ t ∈ Icc a b, IsSignal Ω φ P (ambient Ω (U t))
        (ambient Ω (signalValue H P (U t))) := by sorry
