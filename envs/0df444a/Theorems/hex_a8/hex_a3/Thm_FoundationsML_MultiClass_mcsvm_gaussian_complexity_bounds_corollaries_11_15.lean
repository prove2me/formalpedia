-- Prove2me | Theorems.hex_a8.hex_a3.Thm_FoundationsML_MultiClass_mcsvm_gaussian_complexity_bounds_corollaries_11_15
-- name    : FoundationsML.MultiClass.mcsvm_gaussian_complexity_bounds_corollaries_11_15
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:35:39.998141+00:00
-- url     : https://prove2.me/theorems/a8a3b370-e464-51ef-a6f3-483e3d67a427
-- title:
--   Gaussian complexities of five $\ell_2$-regularized MC-SVM loss classes (Crammer–Singer, logistic, Weston–Watkins, Lee–Lin–Wahba, Jenssen)
-- statement:
--   These are the Gaussian-complexity estimates behind part (a) of Corollaries 11–15 of Lei, Dogan, Zhou and Kloft: the data-dependent bounds for five classical multi-class SVMs with the $\ell_{2,2}$ (Frobenius) regularizer. They are stated for finite subfamilies of the hypothesis class.
--
--   Let $c\ge2$ be the number of classes, $x_1,\dots,x_n\in\mathbb R^d$ feature vectors with labels $y_1,\dots,y_n$, and $A=\sum_i\|x_i\|_2^2$. Let $\{W_t:t\in T\}$ be a finite nonempty family of linear hypotheses with $\|W_t\|_{2,2}=(\sum_j\|W_{t,j}\|_2^2)^{1/2}\le\Lambda$; the score vector of $W_t$ at $x$ is $s=(\langle W_{t,j},x\rangle)_j$. Let $\ell$ be non-increasing and $L_\ell$-Lipschitz, and let $g_1,\dots,g_n$ be independent standard Gaussian variables. Write
--   $$
--   G(\Psi)=\mathbb E\max_{t\in T}\sum_{i=1}^ng_i\,\Psi_{y_i}\big((\langle W_{t,j},x_i\rangle)_j\big).
--   $$
--   Then:
--
--   1. **Crammer–Singer**, $\Psi_y(s)=\max_{y'\ne y}\ell(s_y-s_{y'})$: $G\le\sqrt2\Lambda\cdot2L_\ell\sqrt c\cdot\sqrt A$.
--   2. **Multinomial logistic**, $\Psi_y(s)=\log\sum_je^{s_j-s_y}$: $G\le\sqrt2\Lambda\cdot2\sqrt c\cdot\sqrt A$.
--   3. **Weston–Watkins**, $\Psi_y(s)=\sum_j\ell(s_y-s_j)$: $G\le\sqrt2\Lambda\cdot2L_\ell c\cdot\sqrt A$.
--   4. **Lee–Lin–Wahba**, $\Psi_y(s)=\sum_{j\ne y}\ell(-s_j)$: $G\le\sqrt2\Lambda\cdot L_\ell c\cdot\sqrt A$.
--   5. **Jenssen et al.**, $\Psi_y(s)=\ell(s_y)$: $G\le\sqrt2\Lambda\cdot L_\ell\cdot\sqrt A$.
--
--   Multiplying by $2\sqrt\pi/n$, as in the paper's Theorem 2, gives exactly the constants of Corollaries 11–15 (a), with $\|x_i\|_2^2=K(x_i,x_i)$. For example, $4L_\ell\Lambda\sqrt{2\pi c}\,n^{-1}[\sum_iK(x_i,x_i)]^{1/2}$ for Crammer–Singer and $2L_\ell\Lambda\sqrt{2\pi}\,n^{-1}[\cdots]^{1/2}$ for Jenssen et al. The last bound does not depend on the number of classes.
--
--   **Formalization Note** The Gaussian variables are coordinates of a standard Gaussian vector indexed by $\{1..n\}\sqcup(\{1..n\}\times\{1..c\})$. The maximum over $y'\ne y$ is `Finset.sup'` over `univ.erase y`, whose nonemptiness is a hypothesis.
-- source:
--   Y. Lei, U. Dogan, D.-X. Zhou, M. Kloft, Data-dependent Generalization Bounds for Multi-class Classification, IEEE Trans. Inform. Theory 65(5) (2019); arXiv:1706.09814v2, https://arxiv.org/abs/1706.09814, Section 4.1, Corollaries 11-15 (a) (Gaussian-complexity parts), pp. 14-15

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory ProbabilityTheory Finset
theorem mcsvm_gaussian_complexity_bounds_corollaries_11_15 {T : Type} [Fintype T] [Nonempty T] {n c d : ℕ} (hc : 2 ≤ c)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → Fin c)
    (W : T → Fin c → EuclideanSpace ℝ (Fin d)) (Λ : ℝ) (hΛ : 0 ≤ Λ)
    (hW : ∀ t, (∑ j, ‖W t j‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤ Λ)
    (ℓ : ℝ → ℝ) (Lℓ : ℝ) (hLℓ : 0 ≤ Lℓ) (hanti : Antitone ℓ)
    (hlip : ∀ a b, |ℓ a - ℓ b| ≤ Lℓ * |a - b|) (hne : ∀ i, (univ.erase (y i)).Nonempty) :
    let G : (Fin n → (Fin c → ℝ) → ℝ) → ℝ := fun f =>
      ∫ ω, univ.sup' univ_nonempty
        (fun t => ∑ i, ω (Sum.inl i) * f i (fun j => inner ℝ (W t j) (x i)))
        ∂(Measure.pi fun _ : Fin n ⊕ (Fin n × Fin c) => gaussianReal 0 1)
    let A : ℝ := ∑ i, ‖x i‖ ^ 2
    -- Corollary 11: Crammer–Singer
    G (fun i t => (univ.erase (y i)).sup' (hne i) (fun j => ℓ (t (y i) - t j))) ≤
        Real.sqrt 2 * Λ * (2 * Lℓ * Real.sqrt c) * Real.sqrt A ∧
    -- Corollary 12: multinomial logistic regression
    G (fun i t => Real.log (∑ j, Real.exp (t j - t (y i)))) ≤
        Real.sqrt 2 * Λ * (2 * Real.sqrt c) * Real.sqrt A ∧
    -- Corollary 13: Weston–Watkins
    G (fun i t => ∑ j, ℓ (t (y i) - t j)) ≤ Real.sqrt 2 * Λ * (2 * Lℓ * c) * Real.sqrt A ∧
    -- Corollary 14: Lee–Lin–Wahba
    G (fun i t => ∑ j ∈ univ.erase (y i), ℓ (-t j)) ≤ Real.sqrt 2 * Λ * (Lℓ * c) * Real.sqrt A ∧
    -- Corollary 15: Jenssen et al.
    G (fun i t => ℓ (t (y i))) ≤ Real.sqrt 2 * Λ * Lℓ * Real.sqrt A := by sorry

end FoundationsML.MultiClass
