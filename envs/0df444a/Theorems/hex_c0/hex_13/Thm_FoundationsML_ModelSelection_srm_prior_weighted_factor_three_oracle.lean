-- Prove2me | Theorems.hex_c0.hex_13.Thm_FoundationsML_ModelSelection_srm_prior_weighted_factor_three_oracle
-- name    : FoundationsML.ModelSelection.srm_prior_weighted_factor_three_oracle
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:35:51.663337+00:00
-- url     : https://prove2.me/theorems/c0133d5e-9fc7-5048-bc3b-8f1b3db32e45
-- title:
--   Prior-weighted SRM, fast rate: $R(h_{\hat\imath})\le3R(h_i)+\frac6m\log\frac2{w_i\delta}$
-- statement:
--   A general form of structural risk minimization in which the complexity penalty comes from a prior over a countable family of hypotheses, with a fast-rate guarantee.
--
--   Let $D$ be a probability distribution on a measurable space $\mathcal X$, $c$ a target labeling, and $h_0,h_1,\dots$ a countable family of hypotheses with measurable disagreement sets. Let $w_i\ge0$ be weights with $\sum_iw_i\le1$, a sub-probability "prior" over the family. For a sample $S\sim D^m$, $m\ge1$, let $\hat\imath(S)$ be a penalized empirical risk minimizer: $w_{\hat\imath}>0$ and
--   $$\widehat R_S(h_{\hat\imath})+\frac1m\log\frac1{w_{\hat\imath}}\le\widehat R_S(h_i)+\frac1m\log\frac1{w_i}\quad\text{for all }i\text{ with }w_i>0 .$$
--   Write $R(h)$ for the generalization error. Then for every $\delta>0$, with probability at least $1-\delta$, simultaneously for all $i$ with $w_i>0$,
--   $$R(h_{\hat\imath})\le3\,R(h_i)+\frac6m\log\frac{2}{w_i\,\delta}.$$
--
--   The SRM objective (4.4) penalizes the class index $k$ by $\sqrt{\log k/m}$, which comes from the weights $\propto1/k^2$ in the union bound of Theorem 4.2. Here an arbitrary prior plays that role. For instance, $w=6/(\pi^2k^2|H_k|)$ on the members of $H_k$ recovers SRM over a countable union of finite classes. The guarantee is an oracle inequality with logarithmic penalties $\log(1/w_i)/m$ rather than square roots, at the price of the constant $3$.
--
--   **Formalization Note.** Summability of $w$ is assumed explicitly. The selection rule need not be measurable; the probability is Lean's outer measure.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.3 (structural risk minimization), SRM objective eq. (4.4) and the weighted union bound in the proof of Theorem 4.2, pp. 65-67; exponential-moment (Chernoff) bounds of Appendix D

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Fast-rate ("factor-three") oracle inequality for SRM over a countable family of hypotheses with
prior weights `w` (Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018,
Section 4.3, SRM objective (4.4) and the weighted union bound in the proof of Theorem 4.2, pp. 65-67):
if `h_sel` minimizes `R̂_S(h_i) + log(1/w_i)/m`, then with probability at least `1 − δ`,
`R(h_sel) ≤ 3 R(h_i) + 6 log(2/(w_i δ))/m` for every `i` with `w_i > 0`. -/
theorem srm_prior_weighted_factor_three_oracle {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (h : ℕ → X → Y) (hA : ∀ i, MeasurableSet {x | h i x ≠ c x})
    (w : ℕ → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hws : Summable w) (hw1 : ∑' i, w i ≤ 1)
    (m : ℕ) (hm : 0 < m) (sel : (Fin m → X) → ℕ) (hsel0 : ∀ S, 0 < w (sel S))
    (hopt : ∀ S i, 0 < w i →
      EmpiricalError S c (h (sel S)) + Real.log (1 / w (sel S)) / m ≤
        EmpiricalError S c (h i) + Real.log (1 / w i) / m)
    (δ : ℝ) (hδ0 : 0 < δ) :
    1 - δ ≤ (Measure.pi (fun _ : Fin m => D)
        {S | ∀ i, 0 < w i → GeneralizationError D c (h (sel S)) ≤
          3 * GeneralizationError D c (h i) + 6 * Real.log (2 / (w i * δ)) / m}).toReal := by sorry

end FoundationsML.ModelSelection
