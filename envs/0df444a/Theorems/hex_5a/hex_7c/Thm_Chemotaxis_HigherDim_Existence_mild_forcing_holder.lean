-- Prove2me | Theorems.hex_5a.hex_7c.Thm_Chemotaxis_HigherDim_Existence_mild_forcing_holder
-- name    : Chemotaxis.HigherDim.Existence.mild_forcing_holder
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:15:11.929116+00:00
-- url     : https://prove2.me/theorems/5a7cc6e9-0743-5769-b6fd-a31e35801275
-- title:
--   Hölder regularity in positive time of the nonlinear forcing along a mild solution of a logistic chemotaxis system
-- statement:
--   Let $n\ge 1$ and let $\Omega\subset\mathbb R^n$ be a bounded connected open set with $C^\infty$ boundary, given by $\Omega=\{\varphi<0\}$ for a $C^\infty$ function $\varphi:\mathbb R^n\to\mathbb R$ with $\nabla\varphi(x)\neq 0$ whenever $\varphi(x)=0$. Write $X=C(\overline\Omega)$ for the Banach space of bounded continuous real functions on $\overline\Omega$ with the supremum norm. All gradients below are derivatives taken within $\overline\Omega$, that is, one-sided at boundary points.
--
--   Let $(S(t))_{t\ge 0}$ be a Neumann heat family on $X$, meaning bounded linear operators $S(t):X\to X$ with the following properties. $S(0)$ is the identity, $S(s+t)=S(s)S(t)$ for $s,t\ge 0$, $t\mapsto S(t)g$ is continuous on $[0,\infty)$ for each $g\in X$, and $t\mapsto S(t)$ is continuous and differentiable in operator norm on $(0,\infty)$ with continuous derivative. For $t>0$ and $g\in X$, the function $S(t)g$ has second spatial derivatives that are continuous in $t$ on $(0,\infty)$, solves the heat equation $\partial_t S(t)g=\Delta S(t)g$ on $\overline\Omega$ and satisfies the Neumann condition $\nabla (S(t)g)\cdot\nabla\varphi=0$ on $\partial\Omega$. Moreover $S(t)$ preserves nonnegativity, fixes the constant function $1$ and is a contraction in the supremum norm.
--
--   Fix parameters $\chi>0$, $0<m<1$, $\alpha>0$, $\beta\ge 0$, $\gamma>0$, $\mu>0$, $\nu>0$ and $a_0,b_0\ge 0$. For $w\in X$ let $w_+=\max(w,0)$ and define the signal
--   $$
--   v_w=\nu\int_0^\infty e^{-\mu s}\,S(s)\bigl(w_+^{\gamma}\bigr)\,ds ,
--   $$
--   that is, $v_w=\nu(\mu-\Delta_N)^{-1}w_+^{\gamma}$ for the Neumann Laplacian $\Delta_N$. For positive $w$ with the required regularity, the nonlinear forcing is
--   $$
--   \mathcal F(w)=-\chi m\,w^{m-1}(1+v_w)^{-\beta}\,\nabla v_w\cdot\nabla w-\chi w^{m}\Bigl[(1+v_w)^{-\beta}\bigl(\mu v_w-\nu w^{\gamma}\bigr)-\beta(1+v_w)^{-\beta-1}|\nabla v_w|^2\Bigr]+w\bigl(a_0-b_0w^{\alpha}\bigr).
--   $$
--   It is understood as an element of $X$ when this expression is continuous and bounded on $\overline\Omega$, and as $0$ otherwise. This is the expanded right-hand side of $u_t=\Delta u-\chi\nabla\!\cdot\!\bigl(u^{m}(1+v)^{-\beta}\nabla v\bigr)+a_0u-b_0u^{1+\alpha}$ with $-\Delta v+\mu v=\nu u^{\gamma}$ and Neumann boundary conditions.
--
--   Let $T>0$, $f\in X$ and $U:[0,T)\to X$. Assume that $U$ is a mild solution on $[0,T)$ with initial value $f$, which means the following.
--
--   1. $U(0)=f$ and $U$ is continuous from $[0,T)$ into $X$.
--
--   2. $U(t)(x)>0$ for all $t\in[0,T)$ and $x\in\overline\Omega$.
--
--   3. For every $t\in(0,T)$, $U(t)$ is continuously differentiable on $\overline\Omega$ with bounded value and bounded gradient, and $\sup_{\overline\Omega}|U(s)-U(t)|+\sup_{\overline\Omega}|\nabla(U(s)-U(t))|\to 0$ as $s\to t$ with $s\in(0,T)$.
--
--   4. For every $S_0\in(0,T)$ there is $A\ge 0$ with $\sqrt t\,\sup_{\overline\Omega}|\nabla U(t)|\le A$ for all $t\in(0,S_0]$.
--
--   5. For every $t\in[0,T)$ the Duhamel formula holds in $X$:
--   $$
--   U(t)=S(t)f+\int_0^t S(t-s)\,\mathcal F\bigl(U(s)\bigr)\,ds .
--   $$
--
--   For $\theta\in(0,1)$ and a function $g$ on $\overline\Omega$ put $[g]_\theta=\sup_{x\neq y\in\overline\Omega}|g(x)-g(y)|/|x-y|^{\theta}$ and $\|g\|_{C^\theta}=\sup_{\overline\Omega}|g|+[g]_\theta$. Then for all times $0<t_1<t_2<T$ the following two statements hold.
--
--   1. For each $t\in[t_1,t_2]$ the function $\mathcal F(U(t))$ has $[\mathcal F(U(t))]_{1/4}<\infty$, and
--   $$
--   \bigl\|\mathcal F(U(s))-\mathcal F(U(t))\bigr\|_{C^{1/4}}\longrightarrow 0\qquad\text{as } s\to t,\ s\in[t_1,t_2].
--   $$
--
--   2. There is a constant $B\ge 0$ such that for every $t\in[t_1,t_2]$ the function $\mathcal F(U(t))$ is continuous and bounded on $\overline\Omega$, has $[\mathcal F(U(t))]_{1/2}<\infty$, and satisfies $\|\mathcal F(U(t))\|_{C^{1/2}}\le B$.
--
--   The result states that, away from the initial time, the forcing term evaluated along a mild solution is continuous in time with values in the Hölder space of order $1/4$ and is bounded uniformly in time in the Hölder space of order $1/2$. It is a regularity statement for the forcing term in the Duhamel formula on compact subintervals of $(0,T)$.
-- source:
--   Chemotaxis/HigherDim/Existence/MildSolution.lean, lines 448-547, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_84.hex_e1.Def_Chemotaxis_HigherDim_Existence_MildClass
import Mathlib

set_option maxSynthPendingDepth 3

open Set Filter Topology MeasureTheory Laplacian
open scoped ContDiff BigOperators
open Chemotaxis
open Chemotaxis.HigherDim
open Chemotaxis.HigherDim.Existence
variable {n : ℕ} {Ω : Set (E n)} {φ : Scalar n}

theorem Chemotaxis.HigherDim.Existence.mild_forcing_holder (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    {T a b : ℝ} {f : KFun Ω} {U : ℝ → KFun Ω}
    (hU : IsMildSolution H P T f U)
    (ha : 0 < a) (hab : a < b) (hbT : b < T) :
    HolderTimeContinuous Ω (1 / 4) (Icc a b)
      (fun t => nonlinearForcing H P (U t)) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc a b,
        HolderRegular Ω (1 / 2) (ambient Ω (nonlinearForcing H P (U t))) ∧
        holderNorm Ω (1 / 2) (ambient Ω (nonlinearForcing H P (U t))) ≤ B := by sorry
