-- Prove2me | Theorems.hex_59.hex_2e.Thm_PriorAgnosticAgg_binRegret_eq_posterior
-- name    : PriorAgnosticAgg.binRegret_eq_posterior
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:52:00.236737+00:00
-- url     : https://prove2.me/theorems/592e1267-1b0d-51b8-9cff-dffa02f416ad
-- title:
--   Regret as a bilinear form in the posterior laws
-- statement:
--   **Posterior (bilinear) form of the binary-signal regret.**
--
--   Let $\{\theta_1,\theta_2\}$ be a state space with prior $\lambda=\Pr[\theta=\theta_2]\in(0,1)$. Two experts receive conditionally independent binary signals with $u_i=\Pr[s_i=1\mid\theta_1]$ and $v_i=\Pr[s_i=1\mid\theta_2]$. Write $m_i(s)$ for the marginal probability of $s_i=s$ and $p_i(s)$ for the posterior of $\theta_2$ given $s_i=s$. Then the regret $L(f\mid\Theta,\pi)$ of any aggregator $f$ satisfies
--   $$L(f\mid\Theta,\pi)=\sum_{s_1,s_2\in\{0,1\}} m_1(s_1)\,m_2(s_2)\,\Phi_\lambda\big(p_1(s_1),p_2(s_2)\big),$$
--   where $\Phi_\lambda$ is the posterior kernel of the definition `PriorAgnosticAgg_Phi`.
--
--   In other words, the regret is a bilinear function $\iint\Phi_\lambda\,dP_1\,dP_2$ of the two posterior distributions $P_1$ and $P_2$, each of which has mean $\lambda$ (Bayes plausibility). This is the reformulation $B_{\lambda_2}(f^\dagger\mid P_1,P_2)$ used in the proof of Lemma 3.3, written in the original state space.
--
--   **Formalization Note** The regret is `binRegret`; the marginals and posteriors are `sigM` and `sigP`.
-- source:
--   arXiv:2604.24517v2, proof of Lemma 3.3, p. 11 (eqns (2)-(3) and B_{λ2}(f†|P1,P2) = ∫∫ Φ_{λ2} dP1 dP2)

import Mathlib
import Definitions.hex_70.hex_19.Def_PriorAgnosticAgg_Phi

namespace PriorAgnosticAgg
theorem binRegret_eq_posterior (f : ℝ → ℝ → ℝ) (θ₁ θ₂ lam u₁ v₁ u₂ v₂ : ℝ) (hl0 : 0 < lam) (hl1 : lam < 1)
    (hu₁ : u₁ ∈ Set.Icc (0:ℝ) 1) (hv₁ : v₁ ∈ Set.Icc (0:ℝ) 1) (hu₂ : u₂ ∈ Set.Icc (0:ℝ) 1)
    (hv₂ : v₂ ∈ Set.Icc (0:ℝ) 1) :
    binRegret f θ₁ θ₂ lam u₁ v₁ u₂ v₂ = ∑ s₁ : Bool, ∑ s₂ : Bool,
      sigM lam u₁ v₁ s₁ * sigM lam u₂ v₂ s₂ *
        Phi f θ₁ θ₂ lam (sigP lam u₁ v₁ s₁) (sigP lam u₂ v₂ s₂) := by sorry
end PriorAgnosticAgg
