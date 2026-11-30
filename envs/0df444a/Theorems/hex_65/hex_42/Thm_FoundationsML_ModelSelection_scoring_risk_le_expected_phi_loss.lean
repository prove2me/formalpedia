-- Prove2me | Theorems.hex_65.hex_42.Thm_FoundationsML_ModelSelection_scoring_risk_le_expected_phi_loss
-- name    : FoundationsML.ModelSelection.scoring_risk_le_expected_phi_loss
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:44:14.737509+00:00
-- url     : https://prove2.me/theorems/65425a35-d491-41de-bcec-786b22a63f05
-- title:
--   Surrogate upper bound $R(h)\le L_\Phi(h)$ when $1_{u\le0}\le\Phi(-u)$
-- statement:
--   A convex surrogate upper-bounds the classification risk (Section 4.7, p. 75).
--
--   Let $D_X$ be a probability distribution on a measurable space $X$, let $\eta(x)=\mathbb P[y=+1\mid x]\in[0,1]$ be measurable, and let $\Phi:\mathbb R\to\mathbb R$ satisfy
--   $$1_{u\le0}\le\Phi(-u)\qquad\text{for all }u\in\mathbb R.$$
--   For a measurable scoring function $h:X\to\mathbb R$ (predicting $+1$ iff $h(x)\ge0$) with integrable $\Phi$-loss, the classification risk $R(h)=\mathbb E_{x\sim D_X}[\eta(x)1_{h(x)<0}+(1-\eta(x))1_{h(x)\ge0}]$ and the expected $\Phi$-loss $L_\Phi(h)=\mathbb E_{x\sim D_X}[\eta(x)\Phi(-h(x))+(1-\eta(x))\Phi(h(x))]$ satisfy
--   $$R(h)\le L_\Phi(h).$$
--
--   This is the remark "since $1_{yh(x)\le0}\le\Phi(-yh(x))$, we have $R(h)\le L_\Phi(h)$" that motivates minimizing a convex surrogate in place of the zero-one loss. It applies to the hinge, exponential and logistic losses.
--
--   **Formalization Note.** $R(h)$ is `ScoringRisk DX η h` and $L_\Phi(h)$ is `ExpectedPhiLoss DX η Φ h`. No convexity of $\Phi$ is needed.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.7, p. 75 (remark after Eq. (4.10): 'since 1_{yh(x)<=0} <= Phi(-yh(x)), we have R(h) <= L_Phi(h)')

import Mathlib
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- The surrogate upper bound `R(h) ≤ L_Φ(h)` of Section 4.7 (Mohri, Rostamizadeh & Talwalkar,
*Foundations of Machine Learning*, 2nd ed., 2018, p. 75): if `1_{u ≤ 0} ≤ Φ(−u)` for every `u`,
then the classification risk of a scoring function is at most its expected Φ-loss. -/
theorem scoring_risk_le_expected_phi_loss {X : Type*} [MeasurableSpace X] (DX : Measure X) [IsProbabilityMeasure DX]
    (η : X → ℝ) (hη_meas : Measurable η) (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (Φ : ℝ → ℝ) (hΦ : ∀ u, (if u ≤ 0 then (1 : ℝ) else 0) ≤ Φ (-u))
    (h : X → ℝ) (hh_meas : Measurable h)
    (hh_int : Integrable (fun x => PhiLossPointwise η Φ x (h x)) DX) :
    ScoringRisk DX η h ≤ ExpectedPhiLoss DX η Φ h := by sorry

end FoundationsML.ModelSelection
