-- Prove2me | Theorems.hex_ab.hex_2b.Thm_Chemotaxis_HigherDim_Existence_mild_agree_short_prefix
-- name    : Chemotaxis.HigherDim.Existence.mild_agree_short_prefix
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:14:04.811237+00:00
-- url     : https://prove2.me/theorems/ab2bfcd6-52b1-5865-9f85-dbf3f2aa7ead
-- title:
--   Conditional initial agreement of positive mild solutions
-- statement:
--   Let $n$ be a positive integer and let $\Omega\subseteq\mathbb R^n$ be a bounded, connected open set with a global smooth defining function $\phi$. Thus $\Omega=\{x\mid\phi(x)<0\}$ and $\nabla\phi(x)\ne0$ wherever $\phi(x)=0$. Write $X=C_b(\overline\Omega)$ for the Banach space of bounded continuous real functions on the closure with the supremum norm. Fix a Neumann heat family $H(t)$ of bounded linear maps on $X$, with a bounded operator derivative at positive times and the heat-equation, homogeneous Neumann boundary, continuity, and order properties. The boundary condition uses the normal determined by $\phi$.
--
--   The real system parameters are the chemotactic sensitivity $\chi>0$, flux density exponent $0<m<1$, logistic damping exponent $\alpha>0$, sensitivity decay exponent $\beta\ge0$, signal production exponent $\gamma>0$, signal decay and production rates $\mu>0$ and $\nu>0$, and logistic growth and damping rates $a_{\mathrm{log}}\ge0$ and $b_{\mathrm{log}}\ge0$. Let $F$ be the nonlinear chemotactic and logistic forcing map on density profiles for this heat family and these parameters.
--
--   Let $U$ and $W$ be positive mild solutions with the same initial datum $f\in X$ on $[0,T)$ and $[0,S)$, respectively, where $T$ and $S$ are real. For either solution $Y$ with horizon $L$, this means $Y(0)=f$, continuity in $X$ on $[0,L)$, and strict positivity at every point of $\overline\Omega$ for every time in $[0,L)$. On $(0,L)$ the spatial slices are continuously differentiable up to the boundary and vary continuously in the spatial $C^1$ norm. For every real $R$ with $0<R<L$, there exists a real $A_R\ge0$ such that $\sqrt t\,\lVert\nabla Y(t)\rVert_\infty\le A_R$ for every $t\in(0,R]$, where the norm is the supremum of the spatial derivative on the closure. The mild equation is $Y(t)=H(t)f+\int_{(0,t)}H(t-s)F(Y(s))\,ds$ for every $t\in[0,L)$, with $s$ the integration time.
--
--   The agreement is conditional on a real $b$ with $0<b\le1$, $b<T$, and $b<S$, and on continuity in $X$ of both forcing paths $t\mapsto F(U(t))$ and $t\mapsto F(W(t))$ on $(0,b]$. Under these assumptions,
--
--   $$
--   \exists q\in(0,b]\quad\forall t\in[0,q]\quad U(t)=W(t)\quad\text{in }X.
--   $$
--
--   The result gives uniqueness on some positive initial interval in the stated mild solution class. It does not assert agreement throughout the prescribed interval up to $b$ or throughout the common lifespan.
-- source:
--   Chemotaxis/HigherDim/Existence/Picard.lean, lines 767-929, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_84.hex_e1.Def_Chemotaxis_HigherDim_Existence_MildClass
import Mathlib

set_option maxSynthPendingDepth 3

open Set Filter Topology MeasureTheory
open scoped ContDiff NNReal
open Chemotaxis
open Chemotaxis.HigherDim
open Chemotaxis.HigherDim.Existence
variable {n : ℕ} {Ω : Set (E n)} {φ : Scalar n}
variable {τ δ M : ℝ} {H : NeumannHeat Ω φ} {P : Parameters}
open InnerProductSpace
open scoped BigOperators

theorem Chemotaxis.HigherDim.Existence.mild_agree_short_prefix (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    {T S b : ℝ} {f : KFun Ω} {U W : ℝ → KFun Ω}
    (hU : IsMildSolution H P T f U) (hW : IsMildSolution H P S f W)
    (hb : 0 < b) (hb1 : b ≤ 1) (hbT : b < T) (hbS : b < S)
    (hFcU : ContinuousOn (fun t => nonlinearForcing H P (U t)) (Ioc 0 b))
    (hFcW : ContinuousOn (fun t => nonlinearForcing H P (W t)) (Ioc 0 b)) :
    ∃ q : ℝ, 0 < q ∧ q ≤ b ∧ ∀ t ∈ Icc 0 q, U t = W t := by sorry
