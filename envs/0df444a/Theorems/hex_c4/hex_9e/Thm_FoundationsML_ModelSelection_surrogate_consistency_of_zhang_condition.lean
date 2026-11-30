-- Prove2me | Theorems.hex_c4.hex_9e.Thm_FoundationsML_ModelSelection_surrogate_consistency_of_zhang_condition
-- name    : FoundationsML.ModelSelection.surrogate_consistency_of_zhang_condition
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:00:54.768404+00:00
-- url     : https://prove2.me/theorems/c49eac82-4665-5343-bb22-4d673bf17cd3
-- title:
--   Surrogate consistency: $\mathcal L_\Phi(h_n)\to\mathcal L^*_\Phi\Rightarrow R(h_n)\to R^*$ under Theorem 4.7's condition
-- statement:
--   Minimizing the surrogate loss drives the classification error to the Bayes error (consequence of Theorem 4.7).
--
--   Let $D_{\mathcal X}$ be a probability distribution on $\mathcal X$ and let $\eta:\mathcal X\to[0,1]$ be measurable. Let $\Phi$ be convex and non-decreasing, and let $h^*_\Phi$ be a measurable pointwise minimizer of $L_\Phi(x,u)=\eta(x)\Phi(-u)+(1-\eta(x))\Phi(u)$ with finite expected loss $\mathcal L^*_\Phi=\mathcal L_\Phi(h^*_\Phi)$. Assume the condition of Theorem 4.7: for some $s\ge1$ and $c>0$ and all $x$,
--   $$\big|\eta(x)-\tfrac12\big|^s\le c^s\big[L_\Phi(x,0)-L_\Phi(x,h^*_\Phi(x))\big].$$
--   Let $(h_n)_{n\ge0}$ be measurable scoring functions with finite $\Phi$-loss such that $\mathcal L_\Phi(h_n)\to\mathcal L^*_\Phi$. Then
--   $$R(h_n)\ \longrightarrow\ R^*\qquad(n\to\infty).$$
--
--   Theorem 4.7 shows that the excess error is bounded by a power of the excess $\Phi$-loss, $R(h)-R^*\le2c\,[\mathcal L_\Phi(h)-\mathcal L^*_\Phi]^{1/s}$. Consequently, any procedure that is consistent for the convex surrogate, i.e. drives its $\Phi$-loss to the optimum, is also consistent for the zero-one loss. This is the reason convex surrogates are used in place of the zero-one loss in Section 4.7.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Theorem 4.7 and the remark following it (p. 77)

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk

open MeasureTheory Filter Topology

namespace FoundationsML.ModelSelection

/-- Consistency transfer from Theorem 4.7 (Mohri, Rostamizadeh & Talwalkar, *Foundations of
Machine Learning*, 2nd ed., 2018, Section 4.7, p. 77): under the hypotheses of Theorem 4.7 (with a
measurable integrable pointwise minimizer `h*_Φ`), if a sequence of measurable scoring functions
satisfies `L_Φ(h_n) → L*_Φ`, then `R(h_n) → R*`. -/
theorem surrogate_consistency_of_zhang_condition {X : Type*} [MeasurableSpace X] (DX : Measure X)
    [IsProbabilityMeasure DX] (η : X → ℝ) (hη_meas : Measurable η)
    (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1) (Φ : ℝ → ℝ)
    (hΦconv : ConvexOn ℝ Set.univ Φ) (hΦmono : Monotone Φ)
    (hΦstar : X → ℝ) (hΦstar_meas : Measurable hΦstar)
    (hΦstar_min : ∀ x u, PhiLossPointwise η Φ x (hΦstar x) ≤ PhiLossPointwise η Φ x u)
    (hΦstar_int : Integrable (fun x => PhiLossPointwise η Φ x (hΦstar x)) DX)
    (s c : ℝ) (hs : 1 ≤ s) (hc : 0 < c)
    (hbound : ∀ x, |BayesScore η x| ^ s ≤
      c ^ s * (PhiLossPointwise η Φ x 0 - PhiLossPointwise η Φ x (hΦstar x)))
    (h : ℕ → X → ℝ) (hh_meas : ∀ n, Measurable (h n))
    (hh_int : ∀ n, Integrable (fun x => PhiLossPointwise η Φ x (h n x)) DX)
    (hconv : Tendsto (fun n => ExpectedPhiLoss DX η Φ (h n)) atTop
      (𝓝 (ExpectedPhiLoss DX η Φ hΦstar))) :
    Tendsto (fun n => ScoringRisk DX η (h n)) atTop (𝓝 (ScoringRisk DX η (BayesScore η))) := by sorry

end FoundationsML.ModelSelection
