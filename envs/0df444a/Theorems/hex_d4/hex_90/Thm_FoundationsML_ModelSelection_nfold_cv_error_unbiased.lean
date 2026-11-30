-- Prove2me | Theorems.hex_d4.hex_90.Thm_FoundationsML_ModelSelection_nfold_cv_error_unbiased
-- name    : FoundationsML.ModelSelection.nfold_cv_error_unbiased
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:08:43.866265+00:00
-- url     : https://prove2.me/theorems/d4901443-4f4d-5022-9b76-2fa561f4580e
-- title:
--   $n$-fold CV unbiasedness: $\mathbb E[\widehat R_{\rm CV}]=\mathbb E_{S'\sim D^{m-m/n}}[R(h_{S'})]$
-- statement:
--   The $n$-fold cross-validation error is an unbiased estimate of the error at training size $m(1-1/n)$ (Section 4.5).
--
--   Let $D$ be a distribution on the example space $\mathcal Z$. Consider $n=k+1$ folds of $r\ge1$ points each, so the sample has size $m=nr$. Write the sample as $S=(S_1,\dots,S_n)$ with folds $S_i=(z_{i1},\dots,z_{ir})$, all points drawn i.i.d. from $D$. A learning algorithm trained on $k$ folds $S'\in(\mathcal Z^r)^k$, i.e. on $m-m/n=kr$ points, returns a hypothesis $h_{S'}$. Let $g(S',z)\in[0,1]$ be its loss at $z$, for instance $1_{h_{S'}(x)\ne y}$, and assume $g$ is jointly measurable. With $h_i=h_{S\setminus S_i}$ trained on all but the $i$-th fold, the $n$-fold cross-validation error is
--   $$\widehat R_{\rm CV}(S)=\frac1n\sum_{i=1}^n\frac1r\sum_{j=1}^r g\big(S\setminus S_i,\,z_{ij}\big).$$
--   Then
--   $$\mathop{\mathbb E}_{S\sim D^m}\big[\widehat R_{\rm CV}(S)\big]=\mathop{\mathbb E}_{S'\sim D^{m-m/n}}\big[R(h_{S'})\big],\qquad R(h_{S'})=\mathop{\mathbb E}_{z\sim D}\,g(S',z).$$
--
--   The book observes that each training sample in $n$-fold cross-validation has size $m-m/n=m(1-1/n)$. This theorem shows that the cross-validation error is an exactly unbiased estimate of the expected error of the algorithm at that training size. For $n$ close to $m$ the training size is close to $m$, so the bias with respect to the error at size $m$ is small, as discussed in Section 4.5. The case $r=1$ is leave-one-out cross-validation (`leave_one_out_error_unbiased`).
--
--   **Formalization Note** The sample is indexed as $n$ folds of $r$ points (`Fin (k+1) → Fin r → Z`), and `Fin.removeNth i S` removes the $i$-th fold.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.5, definition of the n-fold cross-validation error and the training-size discussion (pp. 71-72); generalizes Lemma 5.3 (p. 86)

import Mathlib

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- The `n`-fold cross-validation error is an unbiased estimate of the average generalization
error of the algorithm trained on `m − m/n` points (Mohri, Rostamizadeh & Talwalkar,
*Foundations of Machine Learning*, 2nd ed., 2018, Section 4.5, pp. 71–72): with `n = k + 1` i.i.d.
folds of `r` points each (`m = n r`), and `g S' z ∈ [0,1]` the loss at `z` of the hypothesis
trained on the `k` folds `S'`,
`E_S[(1/n) Σ_i (1/r) Σ_j g(S ∖ fold_i, z_{ij})] = E_{S'}[E_{z∼D} g(S', z)]`. -/
theorem nfold_cv_error_unbiased {Z : Type*} [MeasurableSpace Z] (D : Measure Z) [IsProbabilityMeasure D]
    (k r : ℕ) (hr : 0 < r) (g : (Fin k → Fin r → Z) → Z → ℝ) (hg : Measurable (Function.uncurry g))
    (hb : ∀ S z, g S z ∈ Set.Icc (0 : ℝ) 1) :
    ∫ S, (1 / ((k : ℝ) + 1)) * ∑ i : Fin (k + 1),
        ((1 / (r : ℝ)) * ∑ j : Fin r, g (Fin.removeNth i S) (S i j))
        ∂(Measure.pi fun _ : Fin (k + 1) => Measure.pi fun _ : Fin r => D) =
      ∫ S', (∫ z, g S' z ∂D) ∂(Measure.pi fun _ : Fin k => Measure.pi fun _ : Fin r => D) := by sorry

end FoundationsML.ModelSelection
