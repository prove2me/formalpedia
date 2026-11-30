-- Prove2me | Theorems.hex_86.hex_dd.Thm_EthierKurtz_boundaryDiffusion_homog_ivp
-- name    : EthierKurtz.boundaryDiffusion_homog_ivp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T13:56:59.572379+00:00
-- url     : https://prove2.me/theorems/86ddff34-2904-5816-8534-59a6cd9bc6b9
-- title:
--   Existence and uniqueness for the homogeneous resolvent equation $\psi=G\psi$
-- statement:
--   Let $-\infty\le r_0<r_1\le\infty$ and let $a,b$ be continuous on the open interval $I^\circ=(r_0,r_1)$ with $a>0$ there. Consider the homogeneous resolvent equation of the diffusion operator $G=\tfrac a2\frac{d^2}{dx^2}+b\frac{d}{dx}$ at $\lambda=1$,
--
--   $$
--   \psi(x)=\frac{a(x)}2\,\psi''(x)+b(x)\,\psi'(x),\qquad x\in I^\circ .
--   $$
--
--   1. **Existence.** For every $x_0\in I^\circ$ and all $\alpha,\beta\in\mathbb R$ there is a $C^2$ solution $\psi$ on the whole of $I^\circ$ with $\psi(x_0)=\alpha$ and $\psi'(x_0)=\beta$.
--   2. **Uniqueness.** If $I\subseteq I^\circ$ is an open interval containing $x_0$, and $\psi_1,\psi_2$ are $C^2$ solutions on $I$ with the same value and derivative at $x_0$, then $\psi_1=\psi_2$ on $I$.
--
--   These are the standard existence and uniqueness facts for a second-order linear equation with continuous coefficients, stated on the full open interval even when $r_0$ or $r_1$ is infinite. They provide the fundamental solutions used to solve the resolvent equation in Ethier–Kurtz, Chapter 8, Section 1.
--
--   **Formalization Note** The interval $I^\circ$ is the set of reals $x$ with $r_0<x<r_1$ in `EReal`.
-- source:
--   Teschl, Ordinary Differential Equations and Dynamical Systems (AMS GSM 140), Theorem 3.9, p. 81 (global existence/uniqueness for linear systems), applied to the equation of Ethier and Kurtz, Markov Processes (Wiley 1986), Chapter 8, Section 1, pp. 366-367.

import Mathlib

open Filter
open scoped Topology

namespace EthierKurtz

theorem boundaryDiffusion_homog_ivp (r₀ r₁ : EReal) (a b : ℝ → ℝ)
    (ha : ContinuousOn a {x : ℝ | r₀ < (x : EReal) ∧ (x : EReal) < r₁})
    (hb : ContinuousOn b {x : ℝ | r₀ < (x : EReal) ∧ (x : EReal) < r₁})
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x) :
    (∀ x₀ : ℝ, r₀ < (x₀ : EReal) → (x₀ : EReal) < r₁ → ∀ α β : ℝ, ∃ ψ : ℝ → ℝ,
      ContDiffOn ℝ 2 ψ {x : ℝ | r₀ < (x : EReal) ∧ (x : EReal) < r₁} ∧
      (∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ →
        ψ x = a x / 2 * deriv (deriv ψ) x + b x * deriv ψ x) ∧
      ψ x₀ = α ∧ deriv ψ x₀ = β) ∧
    (∀ I : Set ℝ, IsOpen I → I.OrdConnected →
      I ⊆ {x : ℝ | r₀ < (x : EReal) ∧ (x : EReal) < r₁} →
      ∀ x₀ ∈ I, ∀ ψ₁ ψ₂ : ℝ → ℝ, ContDiffOn ℝ 2 ψ₁ I → ContDiffOn ℝ 2 ψ₂ I →
      (∀ x ∈ I, ψ₁ x = a x / 2 * deriv (deriv ψ₁) x + b x * deriv ψ₁ x) →
      (∀ x ∈ I, ψ₂ x = a x / 2 * deriv (deriv ψ₂) x + b x * deriv ψ₂ x) →
      ψ₁ x₀ = ψ₂ x₀ → deriv ψ₁ x₀ = deriv ψ₂ x₀ → ∀ x ∈ I, ψ₁ x = ψ₂ x) := by sorry
