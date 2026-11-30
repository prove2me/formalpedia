-- Prove2me | Theorems.hex_4e.hex_ff.Thm_FoundationsML_ModelSelection_strict_margin_loss_bayes_and_surrogate_bound
-- name    : FoundationsML.ModelSelection.strict_margin_loss_bayes_and_surrogate_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T05:41:12.193511+00:00
-- url     : https://prove2.me/theorems/4eff3119-77aa-4aa2-9a0e-57afa49fab23
-- title:
--   Loss $1_{yh<0}$: Bayes error $0$ and $R_<(h)\le R^*+2c[L_\Phi(h)-L^*_\Phi]^{1/s}$ (Exercise 4.5)
-- statement:
--   Bayes classifier, excess error and surrogate bound for the loss $1_{yh(x)<0}$ (Exercise 4.5).
--
--   Let $D_X$ be a probability distribution on a measurable space $X$ and $\eta(x)=\mathbb P[y=+1\mid x]\in[0,1]$ measurable. Under the loss $1_{yh(x)<0}$ a score $h(x)=0$ is never counted as an error, so the risk of $h:X\to\mathbb R$ is
--   $$R_<(h)=\mathbb E_{x\sim D_X}\big[\eta(x)1_{h(x)<0}+(1-\eta(x))1_{h(x)>0}\big].$$
--
--   1. (Bayes classifier.) The constant score $h\equiv0$ has $R_<(0)=0$, and $R_<(h)\ge0$ for every $h$. So the Bayes error is $R^*_<=0$, attained by the abstaining score $h\equiv0$.
--   2. (Excess error.) Consequently $R_<(h)-R^*_<=R_<(h)$.
--   3. (Counterpart of Theorem 4.7.) Let $\Phi$ be convex with $\Phi(0)\le\Phi(w)$ for $w\ge0$, let $h^*_\Phi$ be a measurable minimizer of the pointwise $\Phi$-loss with integrable loss, and assume $|h^*(x)|^s\le c^s[L_\Phi(x,0)-L_\Phi(x,h^*_\Phi(x))]$ for some $s\ge1$, $c>0$ and all $x$. Then for every measurable $h$ with integrable $\Phi$-loss,
--   $$R_<(h)\le R^*+2c\,\big[L_\Phi(h)-L^*_\Phi\big]^{1/s},$$
--   where $R^*=\mathbb E[\min(\eta,1-\eta)]$ is the Bayes error of the standard zero-one loss.
--
--   Because this loss is trivialized by abstention, its excess error cannot be controlled by the excess $\Phi$-loss alone. The natural counterpart compares $R_<(h)$ with the standard Bayes error $R^*$: since $R_<(h)\le R(h)$, it follows from Theorem 4.7.
--
--   **Formalization Note.** The risks are written as integrals. $R^*$ is `ScoringRisk DX η (BayesScore η)` and $L_\Phi$ is `ExpectedPhiLoss`.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.9, Exercise 4.5 (questions of Exercise 4.4 for the loss 1_{yh(x) < 0}), p. 78

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Exercise 4.5 (Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine Learning*, 2nd ed.,
2018, p. 78) for the loss `1_{y h(x) < 0}`, with risk `R_<(h) = E[η 1_{h<0} + (1−η) 1_{h>0}]`:
(a) `h ≡ 0` has zero risk, so the Bayes error is `0`; (b) the excess error of `h` is `R_<(h) ≥ 0`;
(c) under the assumptions of Theorem 4.7, `R_<(h) ≤ R* + 2c (L_Φ(h) − L*_Φ)^{1/s}`, where `R*` is the
Bayes error of the standard zero-one loss. -/
theorem strict_margin_loss_bayes_and_surrogate_bound {X : Type*} [MeasurableSpace X] (DX : Measure X)
    [IsProbabilityMeasure DX] (η : X → ℝ) (hη_meas : Measurable η)
    (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1) :
    (∫ x, (η x * (if (0 : ℝ) < 0 then (1 : ℝ) else 0) +
        (1 - η x) * (if (0 : ℝ) > 0 then (1 : ℝ) else 0)) ∂DX) = 0 ∧
    (∀ h : X → ℝ, 0 ≤ ∫ x, (η x * (if h x < 0 then (1 : ℝ) else 0) +
        (1 - η x) * (if h x > 0 then (1 : ℝ) else 0)) ∂DX) ∧
    ∀ (Φ : ℝ → ℝ), ConvexOn ℝ Set.univ Φ → (∀ w, 0 ≤ w → Φ 0 ≤ Φ w) →
    ∀ (hΦstar : X → ℝ), Measurable hΦstar →
    (∀ x u, PhiLossPointwise η Φ x (hΦstar x) ≤ PhiLossPointwise η Φ x u) →
    Integrable (fun x => PhiLossPointwise η Φ x (hΦstar x)) DX →
    ∀ (s c : ℝ), 1 ≤ s → 0 < c →
    (∀ x, |BayesScore η x| ^ s ≤
      c ^ s * (PhiLossPointwise η Φ x 0 - PhiLossPointwise η Φ x (hΦstar x))) →
    ∀ (h : X → ℝ), Measurable h →
    Integrable (fun x => PhiLossPointwise η Φ x (h x)) DX →
    ∫ x, (η x * (if h x < 0 then (1 : ℝ) else 0) +
        (1 - η x) * (if h x > 0 then (1 : ℝ) else 0)) ∂DX ≤
      ScoringRisk DX η (BayesScore η) +
        2 * c * (ExpectedPhiLoss DX η Φ h - ExpectedPhiLoss DX η Φ hΦstar) ^ (1 / s) := by sorry

end FoundationsML.ModelSelection
