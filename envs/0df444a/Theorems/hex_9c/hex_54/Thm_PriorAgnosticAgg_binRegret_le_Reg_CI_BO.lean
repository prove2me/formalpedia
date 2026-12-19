-- Prove2me | Theorems.hex_9c.hex_54.Thm_PriorAgnosticAgg_binRegret_le_Reg_CI_BO
-- name    : PriorAgnosticAgg.binRegret_le_Reg_CI_BO
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:43:51.497815+00:00
-- url     : https://prove2.me/theorems/9c549a36-3c77-5cdf-9166-8e0ef8f25f38
-- title:
--   Realizability in $\Pi^{CI}\cap\Pi^{BO}$ when one expert is uninformative
-- statement:
--   **Realizability with one uninformative expert.** Fix states $0\le\theta_1\le\theta_2\le1$, a prior $\lambda=\Pr[\theta=\theta_2]\in[0,1]$, and binary-signal likelihoods $u_i=\Pr[s_i=\mathrm H\mid\theta_1]$, $v_i=\Pr[s_i=\mathrm H\mid\theta_2]$ in $[0,1]$ for $i=1,2$. Let $\mathrm{binRegret}_f(\theta_1,\theta_2,\lambda,u_1,v_1,u_2,v_2)$ be the closed-form regret of an aggregation function $f$ on the corresponding conditionally independent two-signal structure (Lemma 3.3). Assume that one expert is uninformative, i.e. its signal law does not depend on the state:
--   $$u_1=v_1\qquad\text{or}\qquad u_2=v_2 .$$
--   Then the configuration is the regret of an information structure that is **simultaneously** conditionally independent and Blackwell-ordered, has state space $\{\theta_1,\theta_2\}$ and binary signals, and therefore
--   $$\mathrm{binRegret}_f(\theta_1,\theta_2,\lambda,u_1,v_1,u_2,v_2)\;\le\;\sup\big\{\mathrm{regret}_f(I)\;:\;I\in\Pi^{CI}\cap\Pi^{BO},\ \Theta_I=\{\theta_1,\theta_2\},\ |\mathrm{supp}\,\pi_i|\le2\big\}.$$
--
--   The reason is that an uninformative expert's signal is independent of the state, so the informative expert's signal is a sufficient statistic for the pair $(s_1,s_2)$: $\Pr[\theta=\theta_2\mid s_1,s_2]=\Pr[\theta=\theta_2\mid s_j]$, which is the Blackwell order of Section 4.1. The theorem lets two-structure lower-bound arguments of Arieli et al. (2018), whose hard instances have one uninformative expert, certify bounds for the CI and BO classes simultaneously.
--
--   **Formalization Note** `Reg f P` is the supremum, in `EReal`, of the regret over instances satisfying `P`; `IsBlackwellOrdered` is the symmetric reading (either expert may be the sufficient one).
-- source:
--   arXiv:2604.24517v2, Lemma 3.3 (p. 10) and the Blackwell order of Section 4.1 (p. 17: "s₂ is a sufficient statistic for the pair (s₁, s₂) with respect to the state θ")

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret

universe u
namespace PriorAgnosticAgg
open MeasureTheory
theorem binRegret_le_Reg_CI_BO (f : ℝ → ℝ → ℝ) (θ₁ θ₂ : ℝ) (hθ : IsStatePair θ₁ θ₂)
    (lam u₁ v₁ u₂ v₂ : ℝ) (hl : lam ∈ Set.Icc (0:ℝ) 1) (hu₁ : u₁ ∈ Set.Icc (0:ℝ) 1)
    (hv₁ : v₁ ∈ Set.Icc (0:ℝ) 1) (hu₂ : u₂ ∈ Set.Icc (0:ℝ) 1) (hv₂ : v₂ ∈ Set.Icc (0:ℝ) 1)
    (hun : u₁ = v₁ ∨ u₂ = v₂) :
    ((binRegret f θ₁ θ₂ lam u₁ v₁ u₂ v₂ : ℝ) : EReal)
      ≤ Reg.{u} f (fun I => I.IsCI ∧ I.IsBlackwellOrdered ∧ I.θ₁ = θ₁ ∧ I.θ₂ = θ₂ ∧ I.TwoSignals) := by sorry
end PriorAgnosticAgg
