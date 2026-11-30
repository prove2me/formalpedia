-- Prove2me | Theorems.hex_d5.hex_8b.Thm_FoundationsML_MultiClass_schatten_norm_mcsvm_crammer_singer_gaussian_bound_measurable
-- name    : FoundationsML.MultiClass.schatten_norm_mcsvm_crammer_singer_gaussian_bound_measurable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:50:36.260958+00:00
-- url     : https://prove2.me/theorems/d58b60a7-eeee-40f6-a9a8-ae86040ebd8c
-- title:
--   Corollary 18 (a): Schatten-$p$ MC-SVM, $A_{S_p}\le\frac{4\sqrt\pi\Lambda L_\ell\sqrt c\,\kappa_p}{n}[\sum_i\|x_i\|_2^2]^{1/2}$ (measurable suprema)
-- statement:
--   This is a version of part (a) of Corollary 18 of Lei, Dogan, Zhou and Kloft: the Gaussian-complexity generalization bound for Schatten-$p$ norm MC-SVMs with the Crammer–Singer loss. It is stated under explicit measurability hypotheses. For $p>2$ it improves the printed constant $2^{9/4}\pi/\sqrt e\approx9.06$ to $4\sqrt\pi\approx7.09$.
--
--   Let $\ell:\mathbb R\to\mathbb R$ be non-increasing and $L_\ell$-Lipschitz, $L_\ell\ge0$, let $c\ge2$, and let
--   $$
--   \Psi^\ell_y(t)=\max_{y'\ne y}\ell(t_y-t_{y'}),\qquad t\in\mathbb R^c ,
--   $$
--   be the margin-based loss of eq. (23). Let $d,n\ge1$, $p\ge1$, $\Lambda\ge0$, and let $D$ be a probability measure on $\mathbb R^d\times\{1,\dots,c\}$ with sample $S=((x_1,y_1),\dots,(x_n,y_n))\sim D^n$. Identify $w=(w_1,\dots,w_c)$, $w_j\in\mathbb R^d$, with the matrix $W\in\mathbb R^{d\times c}$ whose columns are the $w_j$, and consider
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
--   \mathbb E\Psi^\ell_y(h(x))-\frac1n\sum_i\Psi^\ell_{y_i}(h(x_i))-3B_\Psi\sqrt{\frac{\log(2/\delta)}{2n}}\le\frac{2\sqrt\pi\,\Lambda}{n}\Big[\sum_{i=1}^n\|x_i\|_2^2\Big]^{1/2}\kappa_p\cdot2L_\ell\sqrt c,
--   $$
--   where $\kappa_p=1$ for $p\le2$ and $\kappa_p=\min\{c,d\}^{1/2-1/p}$ for $p>2$.
--
--   For $p>2$ the printed bound is $2^{9/4}\pi\Lambda L_\ell c^{1/2}\min\{c,d\}^{1/2-1/p}(n\sqrt e)^{-1}[\sum_i\|x_i\|_2^2]^{1/2}$, so the displayed bound implies it. For $p\le2$ the paper gives a bound of a different shape, an infimum over $q\in[p,2]$ involving $\|\sum_ix_ix_i^\top\|_{S_{q^*/2}}$.
--
--   **Formalization Note** $\lambda_k(W^\top W)$ are the eigenvalues of the Hermitian matrix $W^\top W$ (`Matrix.IsHermitian.eigenvalues`). The nonemptiness of $\{y'\ne y\}$ is a hypothesis used to form the maximum `Finset.sup'`.
-- source:
--   Y. Lei, U. Dogan, D.-X. Zhou, M. Kloft, Data-dependent Generalization Bounds for Multi-class Classification, IEEE Trans. Inform. Theory 65(5) (2019); arXiv:1706.09814v2, https://arxiv.org/abs/1706.09814, Section 4.4, Corollary 18 (a), p. 17, from Example 1 (eq. (23)), p. 14, and Corollary 4, eq. (16), p. 11

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory ProbabilityTheory Finset Matrix
theorem schatten_norm_mcsvm_crammer_singer_gaussian_bound_measurable {n c d : ℕ} (hn : 1 ≤ n) (hc : 2 ≤ c)
    (D : Measure (EuclideanSpace ℝ (Fin d) × Fin c)) [IsProbabilityMeasure D]
    (p Λ : ℝ) (hp : 1 ≤ p) (hΛ : 0 ≤ Λ)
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
          (if p ≤ 2 then 1 else (min c d : ℝ) ^ (1 / 2 - 1 / p)) *
          (2 * Lℓ * Real.sqrt c)}).toReal := by sorry

end FoundationsML.MultiClass
