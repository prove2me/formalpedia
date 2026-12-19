-- Prove2me | Theorems.hex_a3.hex_12.Thm_ReputationExit_ratio_perturbation
-- name    : ReputationExit.ratio_perturbation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T12:43:01.488289+00:00
-- url     : https://prove2.me/theorems/a312abe4-6461-5d1f-b72f-e5a9cdca50b3
-- title:
--   Perturbation bound for normalized weights
-- statement:
--   This is a perturbation bound for normalized weights. It is a tool for comparing the posterior beliefs of the dissidents at two nearby signals in the regime-change game of Section 5. Such comparisons underlie the uniqueness of the equilibrium cutoff (Proposition 5, p. 36: "$\Phi(c',\cdot)$ … has a unique zero").
--
--   Let $\mu$ be a measure on $\mathbb R$ and $w\ge 0$ an integrable weight with total mass $W=\int w\,d\mu$. Let $g$ be a function with $wg$ integrable, and suppose the weighted size of the perturbation
--   $$M=\int w\,|g|\,d\mu$$
--   satisfies $M<W$. Then for every measurable set $S$,
--   $$\left|\frac{\int_S w(1+g)\,d\mu}{\int w(1+g)\,d\mu}-\frac{\int_S w\,d\mu}{\int w\,d\mu}\right|\le\frac{2M}{W-M}.$$
--
--   In words: reweighting a probability distribution by a factor $1+g$ changes the probability of any event by at most about twice the mean size of $|g|$. In the application, the two distributions are the posteriors of the state at two nearby signals. After a translation, they differ by the factor $1+g$ with $1+g(\theta)=p(\theta+h)/(e^{bh}p(\theta))$.
-- source:
--   Reputation in the Shadow of Exit (mission resource paper), Appendix, proof of Proposition 5, p. 36 (uniqueness of the zero of Phi(c,.)); auxiliary comparison of posteriors at nearby signals

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set

theorem ratio_perturbation {μ : Measure ℝ} (w g : ℝ → ℝ) (S : Set ℝ) (hS : MeasurableSet S)
    (hw : ∀ x, 0 ≤ w x) (hwi : Integrable w μ) (hwg : Integrable (fun x => w x * g x) μ)
    (hMW : ∫ x, w x * |g x| ∂μ < ∫ x, w x ∂μ) :
    |(∫ x in S, w x * (1 + g x) ∂μ) / (∫ x, w x * (1 + g x) ∂μ) -
        (∫ x in S, w x ∂μ) / (∫ x, w x ∂μ)| ≤
      2 * (∫ x, w x * |g x| ∂μ) / ((∫ x, w x ∂μ) - ∫ x, w x * |g x| ∂μ) := by sorry
