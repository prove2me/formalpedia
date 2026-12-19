-- Prove2me | Theorems.hex_5f.hex_c5.Thm_ReputationExit_footnote_22_limit_value_increasing
-- name    : ReputationExit.footnote_22_limit_value_increasing
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:06:40.523437+00:00
-- url     : https://prove2.me/theorems/5fc5892a-7d38-5299-a93d-aca598b08e0b
-- title:
--   Footnote 22: if $\kappa'(0)=0$, the limit commitment value strictly increases at $c=0$
-- statement:
--   This formalizes the analytic content of footnote 22 of Luo, *Reputation in the Shadow of Exit* (p. 22). Theorem 2 assumes "by fiat that $c^*\neq0$", and the footnote remarks: "This assumption can be derived by putting mild regularity conditions on $\kappa$, for example that $\kappa'(0)=0$."
--
--   **Setting.** In the regime-change game of Section 5, the regime commits to a punishment level $c\ge0$ at per-period cost $\kappa(c)$, with $\kappa(0)=0$. As the noise vanishes, the dissidents attack exactly when the strength $\theta$ is below the risk-dominant threshold $\frac1{1+c}$ (p. 21: $\lim_{\varsigma\to0}x^*(c)=\frac1{1+c}$). The regime therefore survives a period with probability
--   $$S(c)=\int_{1/(1+c)}^{\infty}p(\theta)\,d\theta,$$
--   where $p$ is the density of $\theta$. Committing to $c$ forever yields the repeated value $\frac{f\,v}{1-f}$ with $f=S(c)$ and $v=1-\kappa(c)$, that is,
--   $$W(c)=\frac{S(c)\,\big(1-\kappa(c)\big)}{1-S(c)}.$$
--
--   **Statement.** Let $p$ be continuous and integrable with $p(1)>0$ and $S(0)=\int_1^\infty p<1$. Let $\kappa(0)=0$, and let $\kappa$ be differentiable at $0$ with $\kappa'(0)=0$. Then $W$ is differentiable at $0$ with
--   $$W'(0)=\frac{p(1)}{\big(1-S(0)\big)^2}>0,$$
--   and there is $\varepsilon>0$ such that $W(0)<W(c)$ for all $c\in(0,\varepsilon)$.
--
--   So, in the limit of precise signals, the zero punishment $c=0$ is never an optimal commitment posture. A small punishment lowers the attack threshold at first order, which raises survival at rate $p(1)$, while its cost is only second order. This is why $\kappa'(0)=0$ excludes $c^*=0$.
--
--   **Formalization Note** The statement is about the limiting commitment value $W$, with survival evaluated at the risk-dominant threshold. It does not formalize the limit $c^*(0)=\limsup_{\varsigma\to0}c^*(\varsigma)$ itself.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 5.2, footnote 22, p. 22 (with the risk-dominant threshold lim x*(c) = 1/(1+c), p. 21)

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inv
set_option autoImplicit false

namespace ReputationExit

open MeasureTheory

/-- Luo, arXiv:2404.18884v8, footnote 22, p. 22: the assumption `c* ≠ 0` "can be derived by putting mild regularity conditions on κ, for example that κ'(0) = 0" -- the limit commitment value strictly increases at `c = 0`. -/
theorem footnote_22_limit_value_increasing (p κ : ℝ → ℝ) (hpc : Continuous p) (hpi : Integrable p) (hp1 : 0 < p 1)
    (hS1 : ∫ θ in Set.Ici (1 : ℝ), p θ < 1) (hκ0 : κ 0 = 0) (hκ : HasDerivAt κ 0 0) :
    HasDerivAt (fun c : ℝ => (∫ θ in Set.Ici (1 / (1 + c)), p θ) * (1 - κ c) /
        (1 - ∫ θ in Set.Ici (1 / (1 + c)), p θ))
      (p 1 / (1 - ∫ θ in Set.Ici (1 : ℝ), p θ) ^ 2) 0 ∧
    ∃ ε > 0, ∀ c ∈ Set.Ioo 0 ε,
      (∫ θ in Set.Ici (1 / (1 + 0 : ℝ)), p θ) * (1 - κ 0) /
          (1 - ∫ θ in Set.Ici (1 / (1 + 0 : ℝ)), p θ) <
        (∫ θ in Set.Ici (1 / (1 + c)), p θ) * (1 - κ c) /
          (1 - ∫ θ in Set.Ici (1 / (1 + c)), p θ) := by sorry

end ReputationExit
