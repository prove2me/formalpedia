-- Prove2me | Theorems.hex_95.hex_c4.Thm_FoundationsML_ModelSelection_nonstrict_margin_loss_surrogate_bound
-- name    : FoundationsML.ModelSelection.nonstrict_margin_loss_surrogate_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T05:25:46.791885+00:00
-- url     : https://prove2.me/theorems/95c4b55c-9b8b-4b67-848a-134758c9c83e
-- title:
--   Loss $1_{yh\le0}$: $R(h)-R^*\le2c[L_\Phi(h)-L^*_\Phi]^{1/s}+\mathbb P[h=0]$ (Exercise 4.4 (c))
-- statement:
--   Counterpart of Theorem 4.7 for the loss $1_{yh(x)\le0}$ (Exercise 4.4 (c)).
--
--   Let $D_X$, $\eta$, $h^*=\eta-\tfrac12$ and the $\Phi$-loss be as in Theorem 4.7. Let $\Phi$ be convex with $\Phi(0)\le\Phi(w)$ for $w\ge0$ (in particular, any convex non-decreasing $\Phi$), let $h^*_\Phi$ be a measurable pointwise minimizer of $L_\Phi(x,\cdot)$, and assume that for some $s\ge1$, $c>0$ and all $x$,
--   $$|h^*(x)|^s\le c^s\big[L_\Phi(x,0)-L_\Phi(x,h^*_\Phi(x))\big].$$
--   Under the loss $1_{yh(x)\le0}$ the risk is $R_{\le}(h)=\mathbb E[\eta1_{h\le0}+(1-\eta)1_{h\ge0}]$, and the Bayes error is $R^*_{\le}=\mathbb E[\min(\eta,1-\eta)]$ (Exercise 4.4 (a)). Then for every measurable $h$ with finite expected $\Phi$-loss,
--   $$R_{\le}(h)-R^*_{\le}\le2c\,\big[L_\Phi(h)-L^*_\Phi\big]^{1/s}+\mathbb P_{x\sim D_X}[h(x)=0].$$
--
--   The additional term $\mathbb P[h=0]$ cannot be dropped. Take $\eta\equiv\tfrac12$ and $h\equiv0$, with $\Phi$ the hinge loss, $s=1$, $c=\tfrac12$. The excess error is $1-\tfrac12=\tfrac12$, while $L_\Phi(h)=L^*_\Phi=1$. So no bound of the exact form of Theorem 4.7 holds for this loss.
--
--   **Formalization Note.** The risk and the Bayes error under $1_{yh\le0}$ are written as integrals. $L_\Phi$ is `ExpectedPhiLoss`.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.9, Exercise 4.4 (c), p. 78 (counterpart of Theorem 4.7, p. 76, for the loss 1_{yh(x) <= 0})

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Exercise 4.4 (c) (Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine Learning*, 2nd ed.,
2018, p. 78): counterpart of Theorem 4.7 for the loss `1_{y h(x) ≤ 0}`. Under the assumptions of
Theorem 4.7, the excess error under this loss is at most `2c (L_Φ(h) − L*_Φ)^{1/s} + P[h = 0]`. -/
theorem nonstrict_margin_loss_surrogate_bound {X : Type*} [MeasurableSpace X] (DX : Measure X)
    [IsProbabilityMeasure DX] (η : X → ℝ) (hη_meas : Measurable η)
    (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1) (Φ : ℝ → ℝ)
    (hΦconv : ConvexOn ℝ Set.univ Φ) (hΦzero : ∀ w, 0 ≤ w → Φ 0 ≤ Φ w)
    (hΦstar : X → ℝ) (hΦstar_meas : Measurable hΦstar)
    (hΦstar_min : ∀ x u, PhiLossPointwise η Φ x (hΦstar x) ≤ PhiLossPointwise η Φ x u)
    (hΦstar_int : Integrable (fun x => PhiLossPointwise η Φ x (hΦstar x)) DX)
    (s c : ℝ) (hs : 1 ≤ s) (hc : 0 < c)
    (hbound : ∀ x, |BayesScore η x| ^ s ≤
      c ^ s * (PhiLossPointwise η Φ x 0 - PhiLossPointwise η Φ x (hΦstar x)))
    (h : X → ℝ) (hh_meas : Measurable h)
    (hh_int : Integrable (fun x => PhiLossPointwise η Φ x (h x)) DX) :
    (∫ x, (η x * (if h x ≤ 0 then (1 : ℝ) else 0) +
        (1 - η x) * (if 0 ≤ h x then (1 : ℝ) else 0)) ∂DX) -
      ∫ x, min (η x) (1 - η x) ∂DX ≤
    2 * c * (ExpectedPhiLoss DX η Φ h - ExpectedPhiLoss DX η Φ hΦstar) ^ (1 / s) +
      (DX {x | h x = 0}).toReal := by sorry

end FoundationsML.ModelSelection
