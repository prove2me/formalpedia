-- Prove2me | Theorems.hex_76.hex_1d.Thm_FoundationsML_ModelSelection_convex_surrogate_bound_of_zero_le
-- name    : FoundationsML.ModelSelection.convex_surrogate_bound_of_zero_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:29:41.973573+00:00
-- url     : https://prove2.me/theorems/761d60ea-b584-5446-96c8-a9f009b255db
-- title:
--   Theorem 4.7 for convex $\Phi$ with $\Phi(0)\le\Phi(w)$ for $w\ge0$
-- statement:
--   Theorem 4.7 (excess-error bound via a convex surrogate) under a weaker hypothesis than monotonicity.
--
--   Let $D_X$ be a probability distribution on a measurable space $X$, let $\eta(x)=\mathbb P[y=+1\mid x]\in[0,1]$ be measurable, and let $h^*=\eta-\tfrac12$ be the Bayes scoring function with error $R^*$. Let $\Phi:\mathbb R\to\mathbb R$ be convex and satisfy
--   $$\Phi(0)\le\Phi(w)\qquad\text{for all }w\ge0.$$
--   Let $h^*_\Phi$ be a measurable pointwise minimizer of $L_\Phi(x,v)=\eta(x)\Phi(-v)+(1-\eta(x))\Phi(v)$ with finite expected loss $L^*_\Phi$. Assume there exist $s\ge1$ and $c>0$ such that for all $x\in X$,
--   $$|h^*(x)|^s\le c^s\big[L_\Phi(x,0)-L_\Phi(x,h^*_\Phi(x))\big].$$
--   Then for every measurable $h:X\to\mathbb R$ with finite expected $\Phi$-loss,
--   $$R(h)-R^*\le2c\,\big[L_\Phi(h)-L^*_\Phi\big]^{1/s}.$$
--
--   The book assumes $\Phi$ non-decreasing, but its proof uses monotonicity only to compare $\Phi(0)$ with $\Phi(-2h^*(x)h(x))$ on the set where $h(x)h^*(x)\le0$, where the argument is nonnegative. The weakened hypothesis covers the square loss $\Phi(u)=(1+u)^2$ of Exercise 4.2, which is not monotone, as well as every non-decreasing $\Phi$.
--
--   **Formalization Note.** All other hypotheses are those of `convex_surrogate_bound_v2`, with $\Phi$ real-valued and the minimizer $h^*_\Phi$ real-valued.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.7, Theorem 4.7 and its proof, p. 76 (monotonicity used only in the step 'Phi non-decreasing'); generalization needed for Exercises 4.2-4.3, p. 78

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Theorem 4.7 (Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine Learning*, 2nd ed.,
2018, p. 76) with the monotonicity of `Φ` weakened to `Φ(0) ≤ Φ(w)` for all `w ≥ 0`. This covers
non-monotone surrogates such as the square loss `(1 + u)^2` (Exercise 4.2). -/
theorem convex_surrogate_bound_of_zero_le {X : Type*} [MeasurableSpace X] (DX : Measure X)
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
    ScoringRisk DX η h - ScoringRisk DX η (BayesScore η) ≤
      2 * c * (ExpectedPhiLoss DX η Φ h - ExpectedPhiLoss DX η Φ hΦstar) ^ (1 / s) := by sorry

end FoundationsML.ModelSelection
