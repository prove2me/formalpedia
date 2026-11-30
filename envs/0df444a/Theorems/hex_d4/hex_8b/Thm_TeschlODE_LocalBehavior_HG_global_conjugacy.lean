-- Prove2me | Theorems.hex_d4.hex_8b.Thm_TeschlODE_LocalBehavior_HG_global_conjugacy
-- name    : TeschlODE.LocalBehavior.HG.global_conjugacy
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T09:20:49.075487+00:00
-- url     : https://prove2.me/theorems/d48bc797-1641-4357-a6a0-54823f40f29d
-- title:
--   Global Hartman–Grobman: $e^{tA}$ is conjugate to the flow of $A+g$ for small Lipschitz $g$
-- statement:
--   Let $E$ be a real Banach space, $A$ a bounded linear operator on $E$, and $P$ a projection ($P^2=P$) commuting with $A$. Suppose that for some $\tau>0$
--
--   $$
--   \|e^{\tau A}Pv\| \le \tfrac14\|v\|, \qquad \|e^{-\tau A}(v-Pv)\| \le \tfrac14\|v\| \qquad (v\in E),
--   $$
--
--   i.e. the linear flow $e^{tA}$ is hyperbolic with stable part $\operatorname{ran}P$ and unstable part $\ker P$. Then there are constants $\varepsilon_0>0$ and $C$ with the following property. Let $g:E\to E$ satisfy
--
--   $$
--   \|g(x)-g(y)\| \le \varepsilon\|x-y\|, \qquad \|g(x)\|\le M \qquad (x,y\in E)
--   $$
--
--   with $0\le\varepsilon\le\varepsilon_0$, and let $\psi(t,x)$ be a global flow of $\dot x = Ax + g(x)$, i.e. $\psi(0,x)=x$ and $\partial_t\psi(t,x) = A\psi(t,x)+g(\psi(t,x))$ for all $t\in\mathbb{R}$. Then there is a homeomorphism $H:E\to E$ with $\|H(x)-x\|\le CM$ for all $x$ and
--
--   $$
--   H\big(e^{tA}x\big) = \psi\big(t, H(x)\big) \qquad \text{for all } t\in\mathbb{R},\ x\in E .
--   $$
--
--   This is the global step in Teschl's proof of the Hartman–Grobman theorem (Theorem 9.9): after the nonlinearity has been cut off, the modified flow is globally conjugate to its linearization by a homeomorphism of the form identity plus bounded. The bound $\|H-\mathrm{id}\|\le CM$ shows that $H$ is close to the identity when the perturbation is small, which is what makes the conjugacy useful near the fixed point.
--
--   **Formalization Note** The exponential is `NormedSpace.exp` in the Banach algebra of bounded operators; `(-τ) • A` is $-\tau A$.
-- source:
--   Teschl, Ordinary Differential Equations and Dynamical Systems (author's preliminary version of AMS GSM 140, 2012), p. 264, proof of Theorem 9.9 (global step: conjugacy of the time-one maps by Lemma 9.7 and passage to all times via the uniqueness of Corollary 9.8); here with a time-$\tau$ map and the operator bounds $\|e^{\tau A}P\|, \|e^{-\tau A}(1-P)\| \le 1/4$ in place of an adapted norm

import Mathlib

namespace TeschlODE.LocalBehavior.HG

theorem global_conjugacy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A P : E →L[ℝ] E) (τ : ℝ) (hτ : 0 < τ)
    (hPP : ∀ v, P (P v) = P v) (hPA : ∀ v, P (A v) = A (P v))
    (hs : ∀ v, ‖NormedSpace.exp (τ • A) (P v)‖ ≤ ‖v‖ / 4)
    (hu : ∀ v, ‖NormedSpace.exp ((-τ) • A) (v - P v)‖ ≤ ‖v‖ / 4) :
    ∃ ε₀ > 0, ∃ C : ℝ, ∀ (g : E → E) (ε M : ℝ), 0 ≤ ε → ε ≤ ε₀ → 0 ≤ M →
      (∀ x y, ‖g x - g y‖ ≤ ε * ‖x - y‖) → (∀ x, ‖g x‖ ≤ M) →
      ∀ ψ : ℝ → E → E, (∀ x, ψ 0 x = x) →
        (∀ x t, HasDerivAt (fun s => ψ s x) (A (ψ t x) + g (ψ t x)) t) →
        ∃ H : E ≃ₜ E, (∀ x, ‖H x - x‖ ≤ C * M) ∧ ∀ t x, H (NormedSpace.exp (t • A) x) = ψ t (H x) := by sorry

end TeschlODE.LocalBehavior.HG
