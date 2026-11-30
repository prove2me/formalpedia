-- Prove2me | Theorems.hex_d0.hex_f8.Thm_FoundationsML_MultiClass_schatten_norm_mcsvm_crammer_singer_covering_number_bound
-- name    : FoundationsML.MultiClass.schatten_norm_mcsvm_crammer_singer_covering_number_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:35:36.482407+00:00
-- url     : https://prove2.me/theorems/d0f8c201-127e-52af-8985-b3077c0b55c9
-- title:
--   Corollary 18 (b): Schatten-$p$ MC-SVM, $A_{S_p}\le\frac{54L_\ell\Lambda\max_i\|x_i\|_2}{\sqrt n}\kappa_p(1+\log_2^{3/2}(\sqrt2n^{3/2}c))$ (given Thm 23)
-- statement:
--   This is part (b) of Corollary 18 of Lei, Dogan, Zhou and Kloft, the covering-number bound for Schatten-$p$ norm MC-SVMs with the Crammer–Singer loss. It is stated under explicit measurability hypotheses, with the covering-number estimate of Theorem 23 as a hypothesis.
--
--   Let $\ell:\mathbb R\to\mathbb R$ be non-increasing and $L_\ell$-Lipschitz, $L_\ell>0$, and let $c\ge2$. The margin-based loss of Crammer and Singer (eq. (23)) is
--   $$
--   \Psi^\ell_y(t)=\max_{y'\ne y}\ell(t_y-t_{y'}),\qquad t\in\mathbb R^c ,
--   $$
--   so that $\Psi^\ell_y(h(x))=\ell(\rho_h(x,y))$ with the multi-class margin $\rho_h$ of eq. (22).
--
--   Let $n,d\ge1$, $p\ge1$, $\Lambda>0$, let $D$ be a probability measure on $\mathbb R^d\times\{1,\dots,c\}$, and let $S\sim D^n$. Consider $H_{S_p,\Lambda}=\{h_W(x)=(\langle w_j,x\rangle)_j:\ \|W\|_{S_p}\le\Lambda\}$ with losses in $[0,B_\Psi]$, $B_\Psi>0$. Let $B(S)=\max_i\|x_i\|_2$, and let $R(S)=\mathfrak R_{nc}(\tilde H_{S_p})$ be the worst-case Rademacher complexity of Proposition 8. Assume the measurability hypotheses of Corollary 10 and the conditions of Theorem 6 for $L=2L_\ell$ (with $\hat B$ replaced by $\Lambda B(S)$). Then, with probability at least $1-\delta$, every $h\in H_{S_p,\Lambda}$ satisfies
--   $$
--   \mathbb E\Psi^\ell_y(h(x))-\frac1n\sum_i\Psi^\ell_{y_i}(h(x_i))-3B_\Psi\sqrt{\frac{\log(2/\delta)}{2n}}\le\frac{54L_\ell\Lambda B(S)}{\sqrt n}\,\kappa_p\Big(1+\log_2^{3/2}\big(\sqrt2\,n^{3/2}c\big)\Big),
--   $$
--   where $\kappa_p=1$ for $p\le2$ and $\kappa_p=\min\{c,d\}^{\frac12-\frac1p}$ for $p>2$.
--
--   **Formalization Note** The Schatten norm is written through the eigenvalues of $W^{\mathsf H}W$, and feature vectors are elements of `Fin d → ℝ`. The nonemptiness of $\{y'\ne y\}$ is a hypothesis used to form `Finset.sup'`.
-- source:
--   Y. Lei, U. Dogan, D.-X. Zhou, M. Kloft, Data-dependent Generalization Bounds for Multi-class Classification, IEEE Trans. Inform. Theory 65(5) (2019); arXiv:1706.09814v2, https://arxiv.org/abs/1706.09814, Section 4.4, Corollary 18 (b), pp. 17-18, from Example 1 (eq. (23)), p. 14, and Corollary 10, p. 13

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory Finset Matrix
theorem schatten_norm_mcsvm_crammer_singer_covering_number_bound {n c d : ℕ} (hn : 1 ≤ n) (hc : 2 ≤ c)
    (D : Measure ((Fin d → ℝ) × Fin c)) [IsProbabilityMeasure D]
    (p Λ : ℝ) (hp : 1 ≤ p) (hΛ : 0 < Λ)
    (ℓ : ℝ → ℝ) (Lℓ : ℝ) (hLℓ : 0 < Lℓ) (hanti : Antitone ℓ)
    (hlipℓ : ∀ a b, |ℓ a - ℓ b| ≤ Lℓ * |a - b|) (hne : ∀ y : Fin c, (univ.erase y).Nonempty)
    (BΨ : ℝ) (hBΨ : 0 < BΨ) :
    let Ψ : Fin c → (Fin c → ℝ) → ℝ := fun y t => (univ.erase y).sup' (hne y) (fun j => ℓ (t y - t j))
    let sch : Matrix (Fin d) (Fin c) ℝ → ℝ := fun W =>
      (∑ k, ((isHermitian_conjTranspose_mul_self W).eigenvalues k) ^ (p / 2)) ^ (1 / p)
    let H : Set ((Fin d → ℝ) → Fin c → ℝ) :=
      {h | ∃ W : Matrix (Fin d) (Fin c) ℝ, sch W ≤ Λ ∧ h = fun x j => ∑ r, W r j * x r}
    let B : (Fin n → (Fin d → ℝ) × Fin c) → ℝ := fun S =>
      univ.sup' ⟨⟨0, hn⟩, mem_univ _⟩ (fun i => Real.sqrt (∑ r, (S i).1 r ^ 2))
    let R : (Fin n → (Fin d → ℝ) × Fin c) → ℝ := fun S =>
      ⨆ V : Fin n × Fin c → Fin n × Fin c,
        (∑ ε : Fin n × Fin c → Bool,
          ⨆ W : {W : Matrix (Fin d) (Fin c) ℝ // sch W ≤ Λ},
            ∑ a, (if ε a then (1 : ℝ) else -1) * ∑ r, W.1 r (V a).2 * (S (V a).1).1 r) /
          2 ^ (n * c) / (n * c)
    (∀ h ∈ H, ∀ z : (Fin d → ℝ) × Fin c, Ψ z.2 (h z.1) ∈ Set.Icc 0 BΨ) →
    (∀ h ∈ H, Measurable (fun z : (Fin d → ℝ) × Fin c => Ψ z.2 (h z.1))) →
    Measurable (fun S : Fin n → (Fin d → ℝ) × Fin c =>
      sSup ((fun h : (Fin d → ℝ) → Fin c → ℝ => (∫ z, Ψ z.2 (h z.1) ∂D) -
        (1 / (n : ℝ)) * ∑ i, Ψ (S i).2 (h (S i).1)) '' H)) →
    Measurable (fun W : (Fin n → (Fin d → ℝ) × Fin c) × (Fin n → (Fin d → ℝ) × Fin c) =>
      sSup ((fun h : (Fin d → ℝ) → Fin c → ℝ => (1 / (n : ℝ)) *
        ∑ i, (Ψ (W.2 i).2 (h (W.2 i).1) - Ψ (W.1 i).2 (h (W.1 i).1))) '' H)) →
    (∀ σ : Fin n → Bool, Measurable (fun S : Fin n → (Fin d → ℝ) × Fin c =>
      sSup ((fun h : (Fin d → ℝ) → Fin c → ℝ => (1 / (n : ℝ)) *
        ∑ i, (if σ i then (1 : ℝ) else -1) * Ψ (S i).2 (h (S i).1)) '' H))) →
    (∀ (S : Fin n → (Fin d → ℝ) × Fin c), ∀ h ∈ H,
      Real.sqrt ((1 / n) * ∑ i, Ψ (S i).2 (h (S i).1) ^ 2) ≤
        2 * Real.exp 1 * (Λ * B S) * n * c * (2 * Lℓ)) →
    (∀ (S : Fin n → (Fin d → ℝ) × Fin c), ∀ ε > 4 * (2 * Lℓ) * R S,
      ∃ C : Finset (Fin n → ℝ), ∀ h ∈ H, ∃ v ∈ C, ∀ i, |Ψ (S i).2 (h (S i).1) - v i| ≤ ε) →
    (∀ (S : Fin n → (Fin d → ℝ) × Fin c), ∀ ε > 4 * (2 * Lℓ) * R S,
      Real.log (sInf {m | ∃ C : Finset (Fin n → ℝ), C.card = m ∧
        ∀ h ∈ H, ∃ v ∈ C, ∀ i, |Ψ (S i).2 (h (S i).1) - v i| ≤ ε} : ℕ) ≤
        16 * n * c * (2 * Lℓ) ^ 2 * R S ^ 2 / ε ^ 2 *
          Real.log (2 * Real.exp 1 * (Λ * B S) * n * c * (2 * Lℓ) / ε)) →
    ∀ δ : ℝ, 0 < δ → δ < 1 →
    1 - δ ≤ (Measure.pi (fun _ : Fin n => D)
      {S : Fin n → (Fin d → ℝ) × Fin c | ∀ h ∈ H, (∫ z, Ψ z.2 (h z.1) ∂D) -
        (1 / (n : ℝ)) * ∑ i, Ψ (S i).2 (h (S i).1) -
        3 * BΨ * Real.sqrt (Real.log (2 / δ) / (2 * n)) ≤
        54 * Lℓ * Λ * B S / Real.sqrt n * (if p ≤ 2 then 1 else (min c d : ℝ) ^ (1 / 2 - 1 / p)) *
          (1 + Real.logb 2 (Real.sqrt 2 * (n : ℝ) ^ (3 / 2 : ℝ) * c) ^ (3 / 2 : ℝ))}).toReal := by sorry

end FoundationsML.MultiClass
