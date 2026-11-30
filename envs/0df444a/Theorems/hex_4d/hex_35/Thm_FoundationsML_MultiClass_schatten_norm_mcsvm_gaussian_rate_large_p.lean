-- Prove2me | Theorems.hex_4d.hex_35.Thm_FoundationsML_MultiClass_schatten_norm_mcsvm_gaussian_rate_large_p
-- name    : FoundationsML.MultiClass.schatten_norm_mcsvm_gaussian_rate_large_p
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:00:56.289858+00:00
-- url     : https://prove2.me/theorems/4d35782c-ea42-5363-816f-e9d1fe0a760c
-- title:
--   Remark 6, $p>2$: Schatten-$p$ MC-SVM, $A_{S_p}\le\frac{4\sqrt\pi\Lambda L_\ell}{n}c^{1-1/p}[\sum_i\|x_i\|_2^2]^{1/2}$ (measurable suprema)
-- statement:
--   This is the third case of Remark 6 of Lei, Dogan, Zhou and Kloft: for Schatten-$p$ norm MC-SVMs with $p>2$, the Gaussian-complexity bound of Corollary 18 (a) decays as $O\big(n^{-1}c^{1-1/p}[\sum_i\|x_i\|_2^2]^{1/2}\big)$. We state it with an explicit constant and under explicit measurability hypotheses.
--
--   Let $\ell:\mathbb R\to\mathbb R$ be non-increasing and $L_\ell$-Lipschitz, $L_\ell\ge0$, let $c\ge2$, and let
--   $$
--   \Psi^\ell_y(t)=\max_{y'\ne y}\ell(t_y-t_{y'}),\qquad t\in\mathbb R^c ,
--   $$
--   be the margin-based loss of eq. (23). Let $d,n\ge1$, $p>2$, $\Lambda\ge0$, and let $D$ be a probability measure on $\mathbb R^d\times\{1,\dots,c\}$ with sample $S=((x_1,y_1),\dots,(x_n,y_n))\sim D^n$. Identify $w=(w_1,\dots,w_c)$, $w_j\in\mathbb R^d$, with the matrix $W\in\mathbb R^{d\times c}$ whose columns are the $w_j$, and consider
--   $$
--   H_{S_p,\Lambda}=\{h_W(x)=(\langle w_j,x\rangle)_{j=1}^c:\ \|W\|_{S_p}\le\Lambda\},\qquad\|W\|_{S_p}=\Big(\sum_k\lambda_k(W^\top W)^{p/2}\Big)^{1/p}.
--   $$
--   Assume:
--
--   1. every loss $(x,y)\mapsto\Psi^\ell_y(h(x))$, $h\in H_{S_p,\Lambda}$, is measurable with values in $[0,B_\Psi]$, $B_\Psi>0$;
--   2. the suprema over $H_{S_p,\Lambda}$ of the empirical deviation, the ghost-sample difference and the Rademacher sums of the losses are measurable in the samples.
--
--   Then for $0<\delta<1$, with probability at least $1-\delta$, every $h\in H_{S_p,\Lambda}$ satisfies
--   $$
--   \mathbb E\Psi^\ell_y(h(x))-\frac1n\sum_i\Psi^\ell_{y_i}(h(x_i))-3B_\Psi\sqrt{\frac{\log(2/\delta)}{2n}}\le\frac{2\sqrt\pi\,\Lambda}{n}\Big[\sum_{i=1}^n\|x_i\|_2^2\Big]^{1/2}\cdot2L_\ell\,c^{1-\frac1p}.
--   $$
--
--   This matches the rate of the $\ell_p$-norm MC-SVM bound (Corollary 17 (a)) for $p>2$. In Remark 6 it is contrasted with the covering-number rate $O(n^{-1/2}c^{1/2-1/p}\log^{3/2}(n^{3/2}c))$ of Corollary 18 (b).
--
--   **Formalization Note** $\lambda_k(W^\top W)$ are the eigenvalues of the Hermitian matrix $W^\top W$. The nonemptiness of $\{y'\ne y\}$ is a hypothesis used to form the maximum `Finset.sup'`.
-- source:
--   Y. Lei, U. Dogan, D.-X. Zhou, M. Kloft, Data-dependent Generalization Bounds for Multi-class Classification, IEEE Trans. Inform. Theory 65(5) (2019); arXiv:1706.09814v2, https://arxiv.org/abs/1706.09814, Section 4.4, Remark 6 (case p > 2), p. 18, from Corollary 18 (a), p. 17

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory ProbabilityTheory Finset Matrix
theorem schatten_norm_mcsvm_gaussian_rate_large_p {n c d : ℕ} (hn : 1 ≤ n) (hc : 2 ≤ c)
    (D : Measure (EuclideanSpace ℝ (Fin d) × Fin c)) [IsProbabilityMeasure D]
    (p Λ : ℝ) (hp : 2 < p) (hΛ : 0 ≤ Λ)
    (ℓ : ℝ → ℝ) (Lℓ : ℝ) (hLℓ : 0 ≤ Lℓ) (hanti : Antitone ℓ)
    (hlipℓ : ∀ a b, |ℓ a - ℓ b| ≤ Lℓ * |a - b|) (hne : ∀ y : Fin c, (univ.erase y).Nonempty)
    (BΨ : ℝ) (hBΨ : 0 < BΨ) :
    let Ψ : Fin c → (Fin c → ℝ) → ℝ := fun y t => (univ.erase y).sup' (hne y) (fun j => ℓ (t y - t j))
    let mat : (Fin c → EuclideanSpace ℝ (Fin d)) → Matrix (Fin d) (Fin c) ℝ := fun w r j => w j r
    let sch : Matrix (Fin d) (Fin c) ℝ → ℝ := fun W =>
      (∑ k, ((isHermitian_conjTranspose_mul_self W).eigenvalues k) ^ (p / 2)) ^ (1 / p)
    let H : Set (EuclideanSpace ℝ (Fin d) → Fin c → ℝ) :=
      {h | ∃ w : Fin c → EuclideanSpace ℝ (Fin d), sch (mat w) ≤ Λ ∧
        h = fun x j => inner ℝ (w j) x}
    (∀ h ∈ H, ∀ x y, Ψ y (h x) ∈ Set.Icc 0 BΨ) →
    (∀ h ∈ H, Measurable (fun z : EuclideanSpace ℝ (Fin d) × Fin c => Ψ z.2 (h z.1))) →
    Measurable (fun S : Fin n → EuclideanSpace ℝ (Fin d) × Fin c =>
      sSup ((fun h : EuclideanSpace ℝ (Fin d) → Fin c → ℝ => (∫ z, Ψ z.2 (h z.1) ∂D) -
        (1 / (n : ℝ)) * ∑ i, Ψ (S i).2 (h (S i).1)) '' H)) →
    Measurable (fun W : (Fin n → EuclideanSpace ℝ (Fin d) × Fin c) ×
        (Fin n → EuclideanSpace ℝ (Fin d) × Fin c) =>
      sSup ((fun h : EuclideanSpace ℝ (Fin d) → Fin c → ℝ => (1 / (n : ℝ)) *
        ∑ i, (Ψ (W.2 i).2 (h (W.2 i).1) - Ψ (W.1 i).2 (h (W.1 i).1))) '' H)) →
    (∀ σ : Fin n → Bool, Measurable (fun S : Fin n → EuclideanSpace ℝ (Fin d) × Fin c =>
      sSup ((fun h : EuclideanSpace ℝ (Fin d) → Fin c → ℝ => (1 / (n : ℝ)) *
        ∑ i, (if σ i then (1 : ℝ) else -1) * Ψ (S i).2 (h (S i).1)) '' H))) →
    ∀ δ : ℝ, 0 < δ → δ < 1 →
    1 - δ ≤ (Measure.pi (fun _ : Fin n => D)
      {S : Fin n → EuclideanSpace ℝ (Fin d) × Fin c | ∀ h ∈ H, (∫ z, Ψ z.2 (h z.1) ∂D) -
        (1 / (n : ℝ)) * ∑ i, Ψ (S i).2 (h (S i).1) -
        3 * BΨ * Real.sqrt (Real.log (2 / δ) / (2 * n)) ≤
        2 * Λ * Real.sqrt Real.pi / n * Real.sqrt (∑ i, ‖(S i).1‖ ^ 2) *
          (2 * Lℓ * (c : ℝ) ^ (1 - 1 / p))}).toReal := by sorry

end FoundationsML.MultiClass
