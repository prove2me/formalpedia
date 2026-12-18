-- Prove2me | Theorems.hex_cb.hex_b8.Thm_PriorAgnosticAgg_binRegret_normalize
-- name    : PriorAgnosticAgg.binRegret_normalize
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:56:23.974042+00:00
-- url     : https://prove2.me/theorems/cbb83d24-9145-5658-8cc5-159c6240e0f0
-- title:
--   Regret normalization $L(f\mid\Theta,\pi)=\Delta^2 L(f^\dagger\mid\{0,1\},\pi^\dagger)$
-- statement:
--   **Normalization of the state space.**
--
--   Let $\Theta=\{\theta_1,\theta_2\}$ with $\theta_1<\theta_2$ and $\Delta=\theta_2-\theta_1$, let $\lambda\in[0,1]$ be the prior probability of $\theta_2$, and let two experts receive conditionally independent binary signals with $u_i=\Pr[s_i=1\mid\theta_1]$ and $v_i=\Pr[s_i=1\mid\theta_2]$ in $[0,1]$. For an aggregator $f$, define the normalized aggregator
--   $$f^{\dagger}(p_1,p_2)=\frac{f(\theta_1+\Delta p_1,\ \theta_1+\Delta p_2)-\theta_1}{\Delta}.$$
--   Then
--   $$L(f\mid\Theta,\pi)=\Delta^2\,L\big(f^{\dagger}\mid\{0,1\},\pi^{\dagger}\big),$$
--   where $\pi^{\dagger}$ is the same signal structure with the states relabelled $\theta_1\mapsto 0$ and $\theta_2\mapsto 1$.
--
--   This is the identity following eqn. (5) in the proof of Lemma 3.3. It reduces every question about two-point state spaces to the normalized state space $\{0,1\}$, at the price of replacing $f$ by $f^{\dagger}$.
--
--   **Formalization Note** Both regrets are the platform function `binRegret`, with the same $(\lambda,u_1,v_1,u_2,v_2)$.
-- source:
--   arXiv:2604.24517v2, proof of Lemma 3.3, p. 10-11, eqns (2)-(5) and the identity L(f|Θ,π) = Δ²·L(f†|{0,1},π†)

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret

namespace PriorAgnosticAgg
theorem binRegret_normalize (f : ℝ → ℝ → ℝ) (θ₁ θ₂ lam u₁ v₁ u₂ v₂ : ℝ) (hθ : θ₁ < θ₂)
    (hlam : lam ∈ Set.Icc (0:ℝ) 1) (hu₁ : u₁ ∈ Set.Icc (0:ℝ) 1) (hv₁ : v₁ ∈ Set.Icc (0:ℝ) 1)
    (hu₂ : u₂ ∈ Set.Icc (0:ℝ) 1) (hv₂ : v₂ ∈ Set.Icc (0:ℝ) 1) :
    binRegret f θ₁ θ₂ lam u₁ v₁ u₂ v₂ = (θ₂ - θ₁) ^ 2 *
      binRegret (fun p₁ p₂ => (f (θ₁ + (θ₂ - θ₁) * p₁) (θ₁ + (θ₂ - θ₁) * p₂) - θ₁) / (θ₂ - θ₁))
        0 1 lam u₁ v₁ u₂ v₂ := by sorry
end PriorAgnosticAgg
