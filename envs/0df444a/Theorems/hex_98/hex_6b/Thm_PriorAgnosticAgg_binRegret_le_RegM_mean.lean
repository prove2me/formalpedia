-- Prove2me | Theorems.hex_98.hex_6b.Thm_PriorAgnosticAgg_binRegret_le_RegM_mean
-- name    : PriorAgnosticAgg.binRegret_le_RegM_mean
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T16:50:32.247487+00:00
-- url     : https://prove2.me/theorems/986b7b28-7c3c-531a-a015-dace7764f4a0
-- title:
--   Realizability for prior-mean–based marginal-aware aggregators
-- statement:
--   In the known-marginal setting of Section 5, the aggregator observes the marginal laws $P_1,P_2$ of the experts' reports. By Bayes plausibility, $P_1$ identifies the prior mean $\mu=\int x\,dP_1(x)$. Proposition 5.3 and the baselines of Table 6 are aggregators of the form
--   $$g(P_1,P_2)(x_1,x_2)=F\Big(\int x\,dP_1(x),\,x_1,\,x_2\Big),$$
--   which use the marginals only through the identified prior mean.
--
--   This theorem is the realizability half of the binary-signal reduction for such aggregators. Fix states $0\le\theta_1\le\theta_2\le1$, a prior $\lambda=\Pr[\theta=\theta_2]\in[0,1]$, and signal probabilities $u_i=\Pr[s_i=\mathrm H\mid\theta_1]$, $v_i=\Pr[s_i=\mathrm H\mid\theta_2]$ in $[0,1]$. Then the closed-form regret of $F(\mu,\cdot,\cdot)$ with $\mu=(1-\lambda)\theta_1+\lambda\theta_2$ on this conditionally independent binary-signal structure is at most the worst-case regret of $g$:
--   $$L\big(F(\mu,\cdot,\cdot)\mid\theta_1,\theta_2,\lambda;(u_1,v_1),(u_2,v_2)\big)\;\le\;\sup_{\pi\in\Pi^{CI}_{\{\theta_1,\theta_2\}},\ |S_i|\le2}L\big(g(P_1^\pi,P_2^\pi)\mid\Theta,\pi\big).$$
--   Hence every closed-form lower-bound instance in the known-marginal setting transfers to the worst-case regret.
--
--   **Formalization Note** The right side is `RegM (fun P₁ _ => F (∫ x, x ∂P₁)) (fun I => I.IsCI ∧ I.θ₁ = θ₁ ∧ I.θ₂ = θ₂ ∧ I.TwoSignals)` in `EReal`, and the closed form is `binRegret`. The witness is the finite instance whose expert-1 report law has mean $\mu$ (Bayes plausibility).
-- source:
--   arXiv:2604.24517v2, Section 5 (known-marginal setting; Proposition 5.3 and its proof via Lemma 3.3, pp. 22-24; Bayes plausibility, p. 19)

import Mathlib
import Definitions.hex_c1.hex_6c.Def_PriorAgnosticAgg_MarginalAgg
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret

universe u
namespace PriorAgnosticAgg
open MeasureTheory
theorem binRegret_le_RegM_mean (F : ℝ → ℝ → ℝ → ℝ) (θ₁ θ₂ : ℝ) (hθ : IsStatePair θ₁ θ₂)
    (lam u₁ v₁ u₂ v₂ : ℝ) (hl : lam ∈ Set.Icc (0:ℝ) 1) (hu₁ : u₁ ∈ Set.Icc (0:ℝ) 1)
    (hv₁ : v₁ ∈ Set.Icc (0:ℝ) 1) (hu₂ : u₂ ∈ Set.Icc (0:ℝ) 1) (hv₂ : v₂ ∈ Set.Icc (0:ℝ) 1) :
    ((binRegret (F ((1 - lam) * θ₁ + lam * θ₂)) θ₁ θ₂ lam u₁ v₁ u₂ v₂ : ℝ) : EReal)
      ≤ RegM.{u} (fun P₁ _ => F (∫ x, x ∂P₁))
          (fun I => I.IsCI ∧ I.θ₁ = θ₁ ∧ I.θ₂ = θ₂ ∧ I.TwoSignals) := by sorry
end PriorAgnosticAgg
