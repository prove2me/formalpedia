-- Prove2me | Theorems.hex_b4.hex_b3.Thm_FoundationsML_ModelSelection_nfold_cv_error_concentration
-- name    : FoundationsML.ModelSelection.nfold_cv_error_concentration
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:46:38.410137+00:00
-- url     : https://prove2.me/theorems/b4b3c0b3-f47a-5edd-b3e4-c1e696269d4a
-- title:
--   $n$-fold cross-validation error concentrates: $|\widehat R_{\mathrm{CV}}-\bar R|\le\sqrt{\log(2n/\delta)/(2r)}$
-- statement:
--   A deviation bound for the $n$-fold cross-validation error.
--
--   Let $D$ be a probability distribution on a measurable space $\mathcal Z$ of labeled examples. A sample $S$ of $n\,r$ i.i.d. examples is partitioned into $n=k+1$ folds $S_1,\dots,S_n$ of equal size $r\ge1$, as in Section 4.5. For each $i$, the hypothesis $h_i$ is trained on all folds except the $i$-th; its loss on an example $z$ is $L_i(z)=g(S_{-i},z)\in[0,1]$, where $S_{-i}$ denotes the remaining $k$ folds and $g$ is jointly measurable. The $n$-fold cross-validation error and the average generalization error of the fold hypotheses are
--   $$\widehat R_{\mathrm{CV}}=\frac1n\sum_{i=1}^n\frac1r\sum_{j=1}^r g\big(S_{-i},z_{ij}\big),\qquad \bar R=\frac1n\sum_{i=1}^n\mathbb E_{z\sim D}\big[g(S_{-i},z)\big].$$
--   Then for every $\delta>0$, with probability at least $1-\delta$ over $S\sim D^{nr}$,
--   $$\big|\widehat R_{\mathrm{CV}}-\bar R\big|\le\sqrt{\frac{\log(2n/\delta)}{2r}}.$$
--
--   The bound quantifies the variance side of the bias-variance trade-off discussed in Section 4.5. The cross-validation error is an average of $n$ fold errors, each measured on only $r=m/n$ points. Its deviation from the average true error of the fold hypotheses is controlled at scale $\sqrt{\log(n/\delta)/r}$, which grows with the number of folds $n$ at fixed total sample size $m=nr$.
--
--   **Formalization Note.** Folds are indexed by `Fin (k + 1)` and examples within a fold by `Fin r`. The remaining folds $S_{-i}$ are `Fin.removeNth i S`, matching `nfold_cv_error_unbiased`. The loss $g$ is jointly measurable and takes values in $[0,1]$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.5 (n-fold cross-validation, definition of the CV error and the bias-variance discussion), pp. 71-72; Hoeffding's inequality (Theorem D.2) conditioned on the training folds, as in the proof of Proposition 4.3

import Mathlib

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Concentration of the `n`-fold cross-validation error (Mohri, Rostamizadeh & Talwalkar,
*Foundations of Machine Learning*, 2nd ed., 2018, Section 4.5, p. 71): with `n = k + 1` folds of
size `r` and a `[0,1]`-valued loss, with probability at least `1 - δ` the cross-validation error is
within `√(log(2n/δ)/(2r))` of the average generalization error of the `n` fold hypotheses. -/
theorem nfold_cv_error_concentration {Z : Type*} [MeasurableSpace Z] (D : Measure Z) [IsProbabilityMeasure D]
    (k r : ℕ) (hr : 0 < r) (g : (Fin k → Fin r → Z) → Z → ℝ) (hg : Measurable (Function.uncurry g))
    (hb : ∀ S z, g S z ∈ Set.Icc (0 : ℝ) 1) (δ : ℝ) (hδ0 : 0 < δ) :
    1 - δ ≤
      ((Measure.pi fun _ : Fin (k + 1) => Measure.pi fun _ : Fin r => D)
        {S | |(1 / ((k : ℝ) + 1)) * ∑ i : Fin (k + 1),
              ((1 / (r : ℝ)) * ∑ j : Fin r, g (Fin.removeNth i S) (S i j)) -
            (1 / ((k : ℝ) + 1)) * ∑ i : Fin (k + 1), ∫ z, g (Fin.removeNth i S) z ∂D| ≤
          Real.sqrt (Real.log (2 * ((k : ℝ) + 1) / δ) / (2 * r))}).toReal := by sorry

end FoundationsML.ModelSelection
