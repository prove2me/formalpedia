-- Prove2me | Theorems.hex_4a.hex_74.Thm_FoundationsML_ModelSelection_scoring_risk_le_standard_surrogate_losses
-- name    : FoundationsML.ModelSelection.scoring_risk_le_standard_surrogate_losses
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:38:15.151141+00:00
-- url     : https://prove2.me/theorems/4a745be8-2b62-5101-9b5f-cf13394cc1d7
-- title:
--   $R(h)\le\mathcal L_\Phi(h)$ for the hinge, exponential, logistic, square and squared hinge losses
-- statement:
--   The classification risk is bounded by each standard surrogate risk (Section 4.7).
--
--   Let $D_{\mathcal X}$ be a probability distribution on $\mathcal X$, $\eta:\mathcal X\to[0,1]$ measurable, and $h:\mathcal X\to\mathbb R$ a measurable scoring function with classification risk $R(h)$. For a surrogate $\Phi$, let $\mathcal L_\Phi(h)=\mathbb E_x[\eta(x)\Phi(-h(x))+(1-\eta(x))\Phi(h(x))]$. Then
--   $$R(h)\le\mathcal L_\Phi(h)$$
--   holds, whenever the $\Phi$-loss of $h$ is integrable, for each of:
--
--   1. the hinge loss $\Phi(u)=\max(0,1+u)$;
--   2. the exponential loss $\Phi(u)=e^u$;
--   3. the logistic loss $\Phi(u)=\log_2(1+e^u)$;
--   4. the square loss $\Phi(u)=(1+u)^2$;
--   5. the squared hinge loss $\Phi(u)=\max(0,1+u)^2$.
--
--   The book notes on p. 75 that "since $1_{yh(x)\le0}\le\Phi(-yh(x))$, we have $R(h)\le\mathcal L_\Phi(h)$". This theorem applies that observation (`scoring_risk_le_expected_phi_loss`) to each loss of the book's list, using `standard_convex_surrogates_bound_zero_one_loss`.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.7, remark R(h) <= L_Phi(h) (p. 75) and the list of losses (p. 77)

import Mathlib
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- `R(h) ≤ L_Φ(h)` for the standard surrogates (Mohri, Rostamizadeh & Talwalkar, *Foundations
of Machine Learning*, 2nd ed., 2018, Section 4.7, p. 75 and p. 77): for measurable `η ∈ [0,1]`
and measurable `h`, the classification risk is at most the expected hinge, exponential,
logistic, square and squared hinge loss, whenever that loss is integrable. -/
theorem scoring_risk_le_standard_surrogate_losses {X : Type*} [MeasurableSpace X] (DX : Measure X) [IsProbabilityMeasure DX]
    (η : X → ℝ) (hη_meas : Measurable η) (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (h : X → ℝ) (hh_meas : Measurable h) :
    (Integrable (fun x => PhiLossPointwise η (fun u => max 0 (1 + u)) x (h x)) DX →
      ScoringRisk DX η h ≤ ExpectedPhiLoss DX η (fun u => max 0 (1 + u)) h) ∧
    (Integrable (fun x => PhiLossPointwise η Real.exp x (h x)) DX →
      ScoringRisk DX η h ≤ ExpectedPhiLoss DX η Real.exp h) ∧
    (Integrable (fun x => PhiLossPointwise η (fun u => Real.logb 2 (1 + Real.exp u)) x (h x)) DX →
      ScoringRisk DX η h ≤ ExpectedPhiLoss DX η (fun u => Real.logb 2 (1 + Real.exp u)) h) ∧
    (Integrable (fun x => PhiLossPointwise η (fun u => (1 + u) ^ 2) x (h x)) DX →
      ScoringRisk DX η h ≤ ExpectedPhiLoss DX η (fun u => (1 + u) ^ 2) h) ∧
    (Integrable (fun x => PhiLossPointwise η (fun u => (max 0 (1 + u)) ^ 2) x (h x)) DX →
      ScoringRisk DX η h ≤ ExpectedPhiLoss DX η (fun u => (max 0 (1 + u)) ^ 2) h) := by sorry

end FoundationsML.ModelSelection
