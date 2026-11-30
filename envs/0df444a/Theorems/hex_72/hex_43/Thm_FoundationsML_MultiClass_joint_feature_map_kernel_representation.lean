-- Prove2me | Theorems.hex_72.hex_43.Thm_FoundationsML_MultiClass_joint_feature_map_kernel_representation
-- name    : FoundationsML.MultiClass.joint_feature_map_kernel_representation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:29:08.766744+00:00
-- url     : https://prove2.me/theorems/72435fee-868a-5560-9928-32856ebb2e75
-- title:
--   Kernel form of the HMM feature map (Eq. 14) and output-feature discriminant (Prop. 22) (Tsochantaridis et al.)
-- statement:
--   These are two kernel-representation identities for joint feature maps from Tsochantaridis, Joachims, Hofmann and Altun (JMLR 2005): Equation (14) for label sequences and Proposition 22 for output features.
--
--   **1. Kernel form of the HMM feature map (Equation (14)).** Let $x=(x^1,\dots,x^T)$ and $\bar x=(\bar x^1,\dots,\bar x^{T'})$ be input sequences with feature vectors $\Phi(x^t),\Phi(\bar x^s)\in\mathbb R^D$, and let $y,\bar y$ be label sequences over $K$ labels. For $\eta\in\mathbb R$, the HMM joint feature map concatenates emission and transition features:
--   $$
--   \Psi(x,y)=\Bigl(\sum_{t=1}^T\Phi(x^t)\otimes\Lambda_c(y^t),\ \ \eta\sum_{t=1}^{T-1}\Lambda_c(y^t)\otimes\Lambda_c(y^{t+1})\Bigr),
--   $$
--   where $\Lambda_c(k)=e_k$. Then
--   $$
--   \langle\Psi(x,y),\Psi(\bar x,\bar y)\rangle=\sum_{t=1}^{T}\sum_{s=1}^{T'}\delta(y^t,\bar y^s)\,\langle\Phi(x^t),\Phi(\bar x^s)\rangle+\eta^2\sum_{t=1}^{T-1}\sum_{s=1}^{T'-1}\delta(y^t,\bar y^s)\,\delta(y^{t+1},\bar y^{s+1}).
--   $$
--   So the structural SVM on label sequences can be trained with any input kernel $K(x^t,\bar x^s)=\langle\Phi(x^t),\Phi(\bar x^s)\rangle$ in place of explicit features.
--
--   **2. Output-feature discriminant (Proposition 22).** Let $\Lambda(y)\in\mathbb R^R$ be an output-feature vector, $\Phi(x)\in\mathbb R^D$, and let $w\in\mathbb R^{D\cdot R}$ be viewed as a stack of vectors $v_r=(w_{(d,r)})_{d}\in\mathbb R^D$, one for each output feature. Then
--   $$
--   F(x,y;w)=\langle w,\Phi(x)\otimes\Lambda(y)\rangle=\sum_{r=1}^R\lambda_r(y)\,\langle v_r,\Phi(x)\rangle .
--   $$
--   Each output feature $\lambda_r$ thus contributes its own linear score $\langle v_r,\Phi(x)\rangle$, weighted by how strongly the feature is present in $y$.
--
--   **Formalization Note** The source takes $T'=T$; the identity is stated for arbitrary lengths $T,T'$. Sequences are functions on $\mathbb N$. Coordinates of $\Psi$ are indexed by $(\mathrm{Fin}\,D\times\mathrm{Fin}\,K)\oplus(\mathrm{Fin}\,K\times\mathrm{Fin}\,K)$, and inner products are finite sums.
-- source:
--   Tsochantaridis, Joachims, Hofmann and Altun, Large Margin Methods for Structured and Interdependent Output Variables, JMLR 6:1453-1484, 2005, https://www.jmlr.org/papers/volume6/tsochantaridis05a/tsochantaridis05a.pdf, Section 4.2.1 Proposition 22 (p. 1472) and Section 4.3.1 Equation (14) (p. 1475)

import Mathlib

namespace FoundationsML.MultiClass

open Finset

theorem joint_feature_map_kernel_representation {D K R : ℕ} (T T' : ℕ) (Φ Φ' : ℕ → Fin D → ℝ) (η : ℝ) (y y' : ℕ → Fin K)
    (w : Fin D × Fin R → ℝ) (φ : Fin D → ℝ) (Λ : Fin R → ℝ) :
    let Ψ : ℕ → (ℕ → Fin D → ℝ) → (ℕ → Fin K) → (Fin D × Fin K) ⊕ (Fin K × Fin K) → ℝ :=
      fun L F z => Sum.elim (fun p => ∑ t ∈ range L, F t p.1 * (if z t = p.2 then 1 else 0))
        (fun q => η * ∑ t ∈ range (L - 1), (if z t = q.1 ∧ z (t + 1) = q.2 then 1 else 0))
    -- Equation (14): the kernel form of the HMM joint feature map
    ∑ p, Ψ T Φ y p * Ψ T' Φ' y' p =
      ∑ t ∈ range T, ∑ s ∈ range T', (if y t = y' s then 1 else 0) * ∑ d, Φ t d * Φ' s d +
      η ^ 2 * ∑ t ∈ range (T - 1), ∑ s ∈ range (T' - 1),
        (if y t = y' s then 1 else 0) * (if y (t + 1) = y' (s + 1) then 1 else 0) ∧
    -- Proposition 22: the discriminant of `Φ ⊗ Λ` is a Λ-weighted sum of per-feature scores
    ∑ p : Fin D × Fin R, w p * (φ p.1 * Λ p.2) = ∑ r, Λ r * ∑ d, w (d, r) * φ d := by sorry

end FoundationsML.MultiClass
