-- Prove2me | Theorems.hex_b9.hex_e1.Thm_Chemotaxis_HigherDim_FlatCore_false_of_flat_core
-- name    : Chemotaxis.HigherDim.FlatCore.false_of_flat_core
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:47:58.715801+00:00
-- url     : https://prove2.me/theorems/b9e11ddf-9c47-5e16-9787-0e261b585cc5
-- title:
--   Conditional incompatibility of strict positivity with flat-core data
-- statement:
--   Let $n$ be a natural number and $x_0\in\mathbb R^n$. Let $\rho$ and $R$ be the core and outer radii with $0<\rho<R$. Let $\chi>0$ be the chemotactic sensitivity, let $0<m<1$ be the chemotactic power, and let $a,b\ge0$ be the linear growth and nonlinear loss coefficients. The loss exponent $\alpha$ is real with no further restriction. Let $d>0$ be the lower bound for the scalar chemotactic coefficient, let $c$ be the real coefficient in the radial field bound, let $\theta>0$ be the amplitude of the spatial profile, and let $\tau>0$ be the terminal time. Write $L=R^2-\rho^2$ and let the real coefficient $\sigma$ satisfy
--
--   $$
--   \begin{aligned}
--   \sigma&=\chi(1-m)d/4,\\
--   6\theta R L^2&\le\chi(1-m)c/2,\\
--   \theta\bigl(6nL^2+24R^2L+a(1-m)L^3\bigr)&\le\sigma,\\
--   a(1-m)\tau&\le1.
--   \end{aligned}
--   $$
--
--   Write $B_R$ for the open ball of radius $R$ about $x_0$, $\overline B_R$ for the closed ball, and $\partial B_R$ for the sphere of radius $R$. Let $u$ and $D$ be real-valued functions of real time and space in $\mathbb R^n$, and let $G$ be a vector field on the same variables with values in $\mathbb R^n$. Assume that $u$ is jointly continuous and strictly positive at every point of $[0,\tau]\times\overline B_R$. For every $t\in(0,\tau)$ and every $x\in B_R$, assume $u(t,\cdot)$ is twice continuously differentiable at $x$, $u(\cdot,x)$ is differentiable at $t$, and
--
--   $$
--   \partial_t u(t,x)=\Delta u(t,x)-\chi\bigl(m u(t,x)^{m-1}\langle G(t,x),\nabla u(t,x)\rangle+D(t,x)u(t,x)^m\bigr)+u(t,x)\bigl(a-bu(t,x)^\alpha\bigr).
--   $$
--
--   Here $\partial_t$ is the time derivative, $\Delta$ and $\nabla$ are the spatial Laplacian and gradient, and $\langle\cdot,\cdot\rangle$ and $\|\cdot\|$ are the Euclidean inner product and norm. For every $t\in(0,\tau)$ and every $x\in B_R$, require $D(t,x)\ge d$. For every such $t$ and $x$ with $\|x-x_0\|\ge\rho$, require $\langle G(t,x),x-x_0\rangle\ge c\|x-x_0\|$.
--
--   Define the flat-core profile $p(x)=(\max\{0,\|x-x_0\|^2-\rho^2\})^3$. For every $x\in\overline B_R$, require the strict initial inequality $u(0,x)<(\theta p(x)+\sigma\tau)^{1/(1-m)}$. For every $t\in[0,\tau]$ and every $x\in\partial B_R$, require the strict lateral inequality $u(t,x)<(\theta L^3)^{1/(1-m)}$.
--
--   The conditional conclusion is that no such $u$, $D$, and $G$ satisfy all these hypotheses simultaneously.
--
--   This result rules out strict positivity throughout the specified closed cylinder under the interior equation, the coefficient bounds, and the strict initial and lateral bounds. It does not assert existence of a solution or identify the location or time of a zero.
-- source:
--   Chemotaxis/HigherDim/FlatCore.lean, lines 301-500, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_01.hex_fd.Def_Chemotaxis_HigherDim_FlatCoreProfile
import Mathlib

set_option maxSynthPendingDepth 3

open MeasureTheory Set Filter Topology Laplacian InnerProductSpace
open scoped ContDiff
open Chemotaxis
open Chemotaxis.HigherDim
open Chemotaxis.HigherDim.FlatCore

theorem Chemotaxis.HigherDim.FlatCore.false_of_flat_core {n : ℕ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {ρ R χ m a b α d c θ σ τ : ℝ}
    (hρ : 0 < ρ) (hρR : ρ < R) (hχ : 0 < χ) (hm : 0 < m) (hm1 : m < 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : 0 < d) (hθ : 0 < θ) (hτ : 0 < τ)
    (hσ : σ = χ * (1 - m) * d / 4)
    (hθ₁ : θ * (6 * R * (R ^ 2 - ρ ^ 2) ^ 2) ≤ χ * (1 - m) * c / 2)
    (hθ₂ : θ * (6 * (n : ℝ) * (R ^ 2 - ρ ^ 2) ^ 2 + 24 * R ^ 2 * (R ^ 2 - ρ ^ 2)
      + a * (1 - m) * (R ^ 2 - ρ ^ 2) ^ 3) ≤ σ)
    (haτ : a * (1 - m) * τ ≤ 1)
    {u D : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {G : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hcont : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) => u q.1 q.2)
      (Icc 0 τ ×ˢ Metric.closedBall x₀ R))
    (hpos : ∀ t ∈ Icc 0 τ, ∀ x ∈ Metric.closedBall x₀ R, 0 < u t x)
    (hspace : ∀ t ∈ Ioo 0 τ, ∀ x ∈ Metric.ball x₀ R, ContDiffAt ℝ 2 (u t) x)
    (htime : ∀ t ∈ Ioo 0 τ, ∀ x ∈ Metric.ball x₀ R, DifferentiableAt ℝ (fun s => u s x) t)
    (heq : ∀ t ∈ Ioo 0 τ, ∀ x ∈ Metric.ball x₀ R,
      deriv (fun s => u s x) t = Δ (u t) x
        - χ * (m * u t x ^ (m - 1) * inner ℝ (G t x) (gradient (u t) x) + D t x * u t x ^ m)
        + u t x * (a - b * u t x ^ α))
    (hD : ∀ t ∈ Ioo 0 τ, ∀ x ∈ Metric.ball x₀ R, d ≤ D t x)
    (hG : ∀ t ∈ Ioo 0 τ, ∀ x ∈ Metric.ball x₀ R, ρ ≤ ‖x - x₀‖ →
      c * ‖x - x₀‖ ≤ inner ℝ (G t x) (x - x₀))
    (hinit : ∀ x ∈ Metric.closedBall x₀ R,
      u 0 x < (θ * coreProfile ρ x₀ x + σ * τ) ^ (1 / (1 - m)))
    (hside : ∀ t ∈ Icc 0 τ, ∀ x ∈ Metric.sphere x₀ R,
      u t x < (θ * (R ^ 2 - ρ ^ 2) ^ 3) ^ (1 / (1 - m))) :
    False := by sorry
