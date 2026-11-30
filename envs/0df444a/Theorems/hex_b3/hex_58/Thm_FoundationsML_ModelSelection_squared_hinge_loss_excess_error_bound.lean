-- Prove2me | Theorems.hex_b3.hex_58.Thm_FoundationsML_ModelSelection_squared_hinge_loss_excess_error_bound
-- name    : FoundationsML.ModelSelection.squared_hinge_loss_excess_error_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:32:17.612429+00:00
-- url     : https://prove2.me/theorems/b358ccba-92bf-50ff-8cb5-55ee37f2974a
-- title:
--   Squared hinge loss: $R(h)-R^*\le[L_\Phi(h)-L^*_\Phi]^{1/2}$ (Exercise 4.3)
-- statement:
--   Excess-error bound for the squared hinge loss (Exercise 4.3).
--
--   Let $\Phi(u)=\max(0,1+u)^2$. Let $D_X$ be a probability distribution on a measurable space $X$, let $\eta(x)=\mathbb P[y=+1\mid x]\in[0,1]$ be measurable, and let $h^*=\eta-\tfrac12$ be the Bayes scoring function with error $R^*$. Let $h^*_\Phi:X\to\mathbb R$ be a measurable pointwise minimizer of $L_\Phi(x,v)=\eta(x)\Phi(-v)+(1-\eta(x))\Phi(v)$ with finite expected loss $L^*_\Phi$. Then for every measurable $h:X\to\mathbb R$ with finite expected $\Phi$-loss $L_\Phi(h)$,
--   $$R(h)-R^*\le\Big[L_\Phi(h)-L^*_\Phi\Big]^{1/2}.$$
--
--   This is the conclusion of Exercise 4.3: the statement of Theorem 4.7 holds for the squared hinge loss with $s=2$ and $c=\tfrac12$.
--
--   **Formalization Note.** The power $1/2$ is a real power (`rpow`). The proof goes through `convex_surrogate_bound_of_zero_le`. The squared hinge loss is also non-decreasing, so `convex_surrogate_bound_v2` would apply as well.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.9, Exercise 4.3, p. 78

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Exercise 4.3 (Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine Learning*, 2nd ed.,
2018, p. 78): for the squared hinge loss `Φ(u) = max(0, 1 + u)^2`,
`R(h) − R* ≤ (L_Φ(h) − L*_Φ)^{1/2}`. -/
theorem squared_hinge_loss_excess_error_bound {X : Type*} [MeasurableSpace X] (DX : Measure X)
    [IsProbabilityMeasure DX] (η : X → ℝ) (hη_meas : Measurable η)
    (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (hΦstar : X → ℝ) (hΦstar_meas : Measurable hΦstar)
    (hΦstar_min : ∀ x u, PhiLossPointwise η (fun t => (max 0 (1 + t)) ^ 2) x (hΦstar x) ≤
      PhiLossPointwise η (fun t => (max 0 (1 + t)) ^ 2) x u)
    (hΦstar_int : Integrable
      (fun x => PhiLossPointwise η (fun t => (max 0 (1 + t)) ^ 2) x (hΦstar x)) DX)
    (h : X → ℝ) (hh_meas : Measurable h)
    (hh_int : Integrable (fun x => PhiLossPointwise η (fun t => (max 0 (1 + t)) ^ 2) x (h x)) DX) :
    ScoringRisk DX η h - ScoringRisk DX η (BayesScore η) ≤
      (ExpectedPhiLoss DX η (fun t => (max 0 (1 + t)) ^ 2) h -
        ExpectedPhiLoss DX η (fun t => (max 0 (1 + t)) ^ 2) hΦstar) ^ (1 / 2 : ℝ) := by sorry

end FoundationsML.ModelSelection
