-- Prove2me | Theorems.hex_92.hex_d4.Thm_PriorAgnosticAgg_binRegret_le_of_certificate
-- name    : PriorAgnosticAgg.binRegret_le_of_certificate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:52:04.582201+00:00
-- url     : https://prove2.me/theorems/92d4b0cc-1807-5c9d-905e-028de25ed989
-- title:
--   Certificate principle for the binary-signal regret
-- statement:
--   **Certificate principle for the binary-signal regret.**
--
--   Let $\{\theta_1,\theta_2\}$ be a state space with prior $\lambda\in(0,1)$, let $f$ be an aggregator, and let $c\in\mathbb R$. Suppose there are functions $A,C:[0,1]\to\mathbb R$ such that, for all posteriors $p_1,p_2\in[0,1]$,
--   $$\Phi_\lambda(p_1,p_2)\le c+A(p_2)\,(p_1-\lambda)+C(p_1)\,(p_2-\lambda),$$
--   where $\Phi_\lambda$ is the posterior kernel of the definition `PriorAgnosticAgg_Phi`. Then for every conditionally independent binary-signal structure, with $u_i,v_i\in[0,1]$,
--   $$L(f\mid\Theta,\pi)\le c .$$
--
--   This holds because the regret is the bilinear form $\iint\Phi_\lambda\,dP_1\,dP_2$ (proof of Lemma 3.3), and each posterior law $P_i$ has mean $\lambda$. Integrating the majorant against $P_1\otimes P_2$ therefore leaves only $c$. The principle reduces the seven-variable worst-case bounds of Theorem 3.2 and Propositions 3.5 and 5.3 to pointwise inequalities in $(\theta_1,\theta_2,\lambda,p_1,p_2)$. Numerically this relaxation is tight for these bounds.
--
--   **Formalization Note** The regret is `binRegret`.
-- source:
--   arXiv:2604.24517v2, proof of Lemma 3.3, p. 11 (bilinearity of B_{λ2} in (P1,P2) and Bayes plausibility ∫ p P_i(dp) = λ2)

import Mathlib
import Definitions.hex_70.hex_19.Def_PriorAgnosticAgg_Phi

namespace PriorAgnosticAgg
theorem binRegret_le_of_certificate (f : ℝ → ℝ → ℝ) (θ₁ θ₂ lam c : ℝ) (hl0 : 0 < lam) (hl1 : lam < 1)
    (A C : ℝ → ℝ)
    (hcert : ∀ p₁ ∈ Set.Icc (0:ℝ) 1, ∀ p₂ ∈ Set.Icc (0:ℝ) 1,
      Phi f θ₁ θ₂ lam p₁ p₂ ≤ c + A p₂ * (p₁ - lam) + C p₁ * (p₂ - lam))
    (u₁ v₁ u₂ v₂ : ℝ) (hu₁ : u₁ ∈ Set.Icc (0:ℝ) 1) (hv₁ : v₁ ∈ Set.Icc (0:ℝ) 1)
    (hu₂ : u₂ ∈ Set.Icc (0:ℝ) 1) (hv₂ : v₂ ∈ Set.Icc (0:ℝ) 1) :
    binRegret f θ₁ θ₂ lam u₁ v₁ u₂ v₂ ≤ c := by sorry
end PriorAgnosticAgg
