-- Prove2me | Theorems.hex_c8.hex_62.Thm_FoundationsML_MultiClass_gaussian_block_norm_complexity_lower_bound
-- name    : FoundationsML.MultiClass.gaussian_block_norm_complexity_lower_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:42:20.368341+00:00
-- url     : https://prove2.me/theorems/c862beb1-90e2-5efc-91fe-c42f02945298
-- title:
--   Tightness of the $\ell_{2,q}$ Gaussian bound: $\mathbb E\|(\sum_i g_{ij}x_i)_j\|_{2,q}\ge2^{-1/2}c^{1/q}(\sum_i\|x_i\|^2)^{1/2}$
-- statement:
--   This is the lower bound in Remark 7 of Lei, Dogan, Zhou and Kloft ("Tightness of the Rademacher complexity bound"). It shows that the upper bound (40) used in the proof of Corollary 3,
--   $$
--   \mathbb E\big\|\big(\textstyle\sum_ig_{ij}\varphi(x_i)\big)_{j=1}^c\big\|_{2,q^*}\le c^{1/q^*}\Big[q^*\sum_i\|\varphi(x_i)\|^2\Big]^{1/2},
--   $$
--   is tight up to a constant factor. In particular, the Gaussian complexity of the class grows exactly like $\sqrt c$ when $q=2$.
--
--   Let $x_1,\dots,x_n\in\mathbb R^d$, $c\ge1$ and $q\ge1$ (the paper's $q^*$). Let $(g_{ij})_{i\le n,\,j\le c}$ be independent standard Gaussian variables. For $W=(w_1,\dots,w_c)$ with $w_j\in\mathbb R^d$, write $\|W\|_{2,q}=(\sum_j\|w_j\|_2^q)^{1/q}$. Then
--   $$
--   \mathbb E\Big\|\Big(\sum_{i=1}^ng_{ij}x_i\Big)_{j=1}^c\Big\|_{2,q}\ \ge\ 2^{-1/2}\,c^{1/q}\Big(\sum_{i=1}^n\|x_i\|_2^2\Big)^{1/2}.
--   $$
--
--   **Formalization Note** The Gaussian array is the product measure $\bigotimes_{(i,j)}N(0,1)$ on $\mathbb R^{\{1..n\}\times\{1..c\}}$. The vectors $x_i$ play the role of the feature vectors $\varphi(x_i)$, with $\|\varphi(x_i)\|^2=K(x_i,x_i)$; vectors of $\mathbb R^d$ carry the Euclidean norm.
-- source:
--   Y. Lei, U. Dogan, D.-X. Zhou, M. Kloft, Data-dependent Generalization Bounds for Multi-class Classification, IEEE Trans. Inform. Theory 65(5) (2019); arXiv:1706.09814v2, https://arxiv.org/abs/1706.09814, Section 6.1, Remark 7 (Tightness of the Rademacher Complexity Bound), pp. 27-28

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory ProbabilityTheory Finset Real
theorem gaussian_block_norm_complexity_lower_bound {n c d : ℕ} (hc : 1 ≤ c) (x : Fin n → EuclideanSpace ℝ (Fin d)) (q : ℝ)
    (hq : 1 ≤ q) :
    (2 : ℝ) ^ (-(1 : ℝ) / 2) * (c : ℝ) ^ (1 / q) * Real.sqrt (∑ i, ‖x i‖ ^ 2) ≤
      ∫ ω, (∑ j, ‖∑ i, ω (i, j) • x i‖ ^ q) ^ (1 / q)
        ∂(Measure.pi fun _ : Fin n × Fin c => gaussianReal 0 1) := by sorry

end FoundationsML.MultiClass
