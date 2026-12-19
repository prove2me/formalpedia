-- Prove2me | Theorems.hex_ad.hex_dd.Thm_PriorAgnosticAgg_RegM_CI_eq_iSup_binRegret
-- name    : PriorAgnosticAgg.RegM_CI_eq_iSup_binRegret
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:09:30.981292+00:00
-- url     : https://prove2.me/theorems/adddf615-5a49-5de0-b90c-b00e6b56ca53
-- title:
--   Known-marginal Lemma 3.3 as an identity for prior-mean–based aggregators
-- statement:
--   This is the known-marginal counterpart of Lemma 3.3, in exact form; it is the reduction invoked in the proof of Proposition 5.3. Let $F(\mu,x_1,x_2)$ be a family of aggregation functions indexed by a prior mean $\mu\in[0,1]$. Each $F(\mu,\cdot,\cdot)$ maps $[0,1]^2$ into $[0,1]$ and is Borel measurable. Consider the marginal-aware aggregator that plugs in the prior mean identified from expert 1's marginal report distribution:
--   $$g(P_1,P_2)=F\Big(\int x\,dP_1(x),\cdot,\cdot\Big).$$
--   Fix a state space $\Theta=\{\theta_1,\theta_2\}$ with $0\le\theta_1\le\theta_2\le1$. Then
--   $$\sup_{\pi\in\Pi^{CI}_\Theta}L\big(g(P_1^\pi,P_2^\pi)\mid\Theta,\pi\big)=\sup_{\lambda,u_1,v_1,u_2,v_2\in[0,1]}L\big(F((1-\lambda)\theta_1+\lambda\theta_2,\cdot,\cdot)\mid\theta_1,\theta_2,\lambda;(u_1,v_1),(u_2,v_2)\big).$$
--   The left side ranges over all priors and all conditionally independent information structures on $\Theta$ with arbitrary signal spaces. The right side is the closed-form regret on binary-signal structures with prior $\Pr[\theta=\theta_2]=\lambda$ and signal probabilities $u_i=\Pr[s_i=\mathrm H\mid\theta_1]$, $v_i=\Pr[s_i=\mathrm H\mid\theta_2]$.
--
--   In particular, the bound of Proposition 5.3 for $F(\mu,\cdot,\cdot)=f^{\mu}_{0.656089,\,0.498268}$ is equivalent to a bound on an explicit seven-parameter function. The marginals enter only through $\mu=(1-\lambda)\theta_1+\lambda\theta_2$.
--
--   **Formalization Note** The left side is `RegM (fun P₁ _ => F (∫ x, x ∂P₁)) (fun I => I.IsCI ∧ I.θ₁ = θ₁ ∧ I.θ₂ = θ₂)` in `EReal`, `binRegret` is the closed form, and `IsAggFn` means maps $[0,1]^2$ into $[0,1]$.
-- source:
--   arXiv:2604.24517v2, proof of Proposition 5.3 ('Invoking Lemma 3.3, it suffices to consider information structures where each expert receives at most two signals'), pp. 23-24; Lemma 3.3, p. 10

import Mathlib
import Definitions.hex_c1.hex_6c.Def_PriorAgnosticAgg_MarginalAgg
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret

universe u
namespace PriorAgnosticAgg
open MeasureTheory
theorem RegM_CI_eq_iSup_binRegret (F : ℝ → ℝ → ℝ → ℝ)
    (hF : ∀ μ ∈ Set.Icc (0:ℝ) 1, IsAggFn (F μ)) (hFm : ∀ μ, Measurable (Function.uncurry (F μ)))
    (θ₁ θ₂ : ℝ) (hθ : IsStatePair θ₁ θ₂) :
    RegM.{u} (fun P₁ _ => F (∫ x, x ∂P₁)) (fun I => I.IsCI ∧ I.θ₁ = θ₁ ∧ I.θ₂ = θ₂)
      = ⨆ (lam : ℝ) (_ : lam ∈ Set.Icc (0:ℝ) 1) (u₁ : ℝ) (_ : u₁ ∈ Set.Icc (0:ℝ) 1)
          (v₁ : ℝ) (_ : v₁ ∈ Set.Icc (0:ℝ) 1) (u₂ : ℝ) (_ : u₂ ∈ Set.Icc (0:ℝ) 1)
          (v₂ : ℝ) (_ : v₂ ∈ Set.Icc (0:ℝ) 1),
          ((binRegret (F ((1 - lam) * θ₁ + lam * θ₂)) θ₁ θ₂ lam u₁ v₁ u₂ v₂ : ℝ) : EReal) := by sorry
end PriorAgnosticAgg
