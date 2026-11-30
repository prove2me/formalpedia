-- Prove2me | Theorems.hex_be.hex_ad.Thm_FoundationsML_MultiClass_gaussian_series_first_moment_lower_bound
-- name    : FoundationsML.MultiClass.gaussian_series_first_moment_lower_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:27:16.476649+00:00
-- url     : https://prove2.me/theorems/beadc4e6-bb1b-5b0d-b071-8bd1fc164876
-- title:
--   Gaussian Khintchine–Kahane (A.2) with sharp constant: $\mathbb E\|\sum_i g_iv_i\|\ge\sqrt{2/\pi}\,(\sum_i\|v_i\|^2)^{1/2}$
-- statement:
--   This is the Gaussian case of the lower Khintchine–Kahane inequality (A.2) of Lei, Dogan, Zhou and Kloft (Appendix A, Lemma A.1 (a)), with the sharp constant $\sqrt{2/\pi}$ in place of the paper's $2^{-1/2}$. The paper uses it in Remark 7 to show that its Gaussian-complexity bound for $\ell_{2,p}$-norm classes is tight up to a constant.
--
--   Let $v_i\in\mathbb R^d$ for $i$ in a finite index set $I$, and let $(g_i)_{i\in I}$ be independent standard Gaussian random variables. Then
--   $$
--   \mathbb E\Big\|\sum_{i\in I}g_iv_i\Big\|_2\ \ge\ \sqrt{\frac2\pi}\,\Big(\sum_{i\in I}\|v_i\|_2^2\Big)^{1/2}.
--   $$
--   Since $\sqrt{2/\pi}\approx0.798>2^{-1/2}\approx0.707$, this implies the Gaussian version of (A.2), $\mathbb E\|\sum_ig_iv_i\|\ge2^{-1/2}(\sum_i\|v_i\|^2)^{1/2}$, which the paper states for vectors of a Hilbert space. The constant is attained when all $v_i$ are collinear, since then $\sum_ig_iv_i$ is a one-dimensional Gaussian vector and $\mathbb E|N(0,1)|=\sqrt{2/\pi}$.
--
--   **Formalization Note** The Gaussian vector is the product measure $\bigotimes_{i\in I}N(0,1)$ on $\mathbb R^I$, and $\mathbb R^d$ carries the Euclidean norm (`EuclideanSpace ℝ (Fin d)`). A finite family in a Hilbert space spans a finite-dimensional subspace isometric to some $\mathbb R^d$, so this covers the paper's setting.
-- source:
--   Y. Lei, U. Dogan, D.-X. Zhou, M. Kloft, Data-dependent Generalization Bounds for Multi-class Classification, IEEE Trans. Inform. Theory 65(5) (2019); arXiv:1706.09814v2, https://arxiv.org/abs/1706.09814, Appendix A, Lemma A.1 (a), eq. (A.2) (Gaussian case, stated after (A.2)), p. 37; constant sqrt(2/pi) strengthens the paper's 2^{-1/2}

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory ProbabilityTheory Finset Real
theorem gaussian_series_first_moment_lower_bound {ι : Type} [Fintype ι] {d : ℕ} (v : ι → EuclideanSpace ℝ (Fin d)) :
    Real.sqrt (2 / π) * Real.sqrt (∑ i, ‖v i‖ ^ 2) ≤
      ∫ g, ‖∑ i, g i • v i‖ ∂(Measure.pi fun _ : ι => gaussianReal 0 1) := by sorry

end FoundationsML.MultiClass
