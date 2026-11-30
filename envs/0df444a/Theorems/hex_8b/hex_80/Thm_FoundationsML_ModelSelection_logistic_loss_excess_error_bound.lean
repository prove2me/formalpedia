-- Prove2me | Theorems.hex_8b.hex_80.Thm_FoundationsML_ModelSelection_logistic_loss_excess_error_bound
-- name    : FoundationsML.ModelSelection.logistic_loss_excess_error_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:18:34.546745+00:00
-- url     : https://prove2.me/theorems/8b8022df-6f4b-465d-aab0-2a3a17be2902
-- title:
--   Logistic loss: $R(h)-R^*\le\sqrt2\,[L_\Phi(h)-L^*_\Phi]^{1/2}$
-- statement:
--   Excess-error bound for the logistic loss (Theorem 4.7 with $s=2$, $c=1/\sqrt2$).
--
--   Let $D_X$ be a probability distribution on a measurable space $X$, let $\eta(x)=\mathbb P[y=+1\mid x]\in[0,1]$ be measurable, let $h^*=\eta-\tfrac12$ be the Bayes scoring function with error $R^*$, and let $\Phi(u)=\log_2(1+e^u)$ be the logistic loss. Let $h^*_\Phi:X\to\mathbb R$ be a measurable pointwise minimizer of $L_\Phi(x,v)=\eta(x)\log_2(1+e^{-v})+(1-\eta(x))\log_2(1+e^{v})$ with finite expected loss $L^*_\Phi$. Then for every measurable $h:X\to\mathbb R$ with finite expected logistic loss $L_\Phi(h)$,
--   $$R(h)-R^*\le\sqrt2\,\Big[L_\Phi(h)-L^*_\Phi\Big]^{1/2}.$$
--
--   The excess classification error is thus controlled by the square root of the excess logistic loss, the loss minimized by logistic regression. It is the logistic-loss instance of the list after Theorem 4.7.
--
--   **Formalization Note.** Hypotheses are those of `convex_surrogate_bound_v2` with $\Phi(u)=\log_2(1+e^u)$; convexity (via the monotone derivative $e^u/(1+e^u)$) and monotonicity of $\Phi$ are proved. A real minimizer exists at $x$ only when $0<\eta(x)<1$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.7, Theorem 4.7 (p. 76) with the logistic-loss constants s = 2, c = 1/sqrt 2 listed on p. 77

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Theorem 4.7 instantiated for the logistic loss `Φ(u) = log₂(1 + exp u)` (`s = 2`,
`c = 1/√2`; Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018,
p. 77): `R(h) − R* ≤ √2 (L_Φ(h) − L*_Φ)^{1/2}`. -/
theorem logistic_loss_excess_error_bound {X : Type*} [MeasurableSpace X] (DX : Measure X)
    [IsProbabilityMeasure DX] (η : X → ℝ) (hη_meas : Measurable η)
    (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (hΦstar : X → ℝ) (hΦstar_meas : Measurable hΦstar)
    (hΦstar_min : ∀ x u, PhiLossPointwise η (fun t => Real.logb 2 (1 + Real.exp t)) x (hΦstar x) ≤
      PhiLossPointwise η (fun t => Real.logb 2 (1 + Real.exp t)) x u)
    (hΦstar_int : Integrable (fun x => PhiLossPointwise η (fun t => Real.logb 2 (1 + Real.exp t)) x (hΦstar x)) DX)
    (h : X → ℝ) (hh_meas : Measurable h)
    (hh_int : Integrable (fun x => PhiLossPointwise η (fun t => Real.logb 2 (1 + Real.exp t)) x (h x)) DX) :
    ScoringRisk DX η h - ScoringRisk DX η (BayesScore η) ≤
      Real.sqrt 2 * (ExpectedPhiLoss DX η (fun t => Real.logb 2 (1 + Real.exp t)) h -
        ExpectedPhiLoss DX η (fun t => Real.logb 2 (1 + Real.exp t)) hΦstar) ^ (1 / 2 : ℝ) := by sorry

end FoundationsML.ModelSelection
