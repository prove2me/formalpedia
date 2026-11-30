-- Prove2me | Theorems.hex_5c.hex_cc.Thm_FoundationsML_MultiClass_top_k_mcsvm_covering_number_bound
-- name    : FoundationsML.MultiClass.top_k_mcsvm_covering_number_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:38:32.312257+00:00
-- url     : https://prove2.me/theorems/5ccc5a87-7303-53ae-a56f-f54df1af1b79
-- title:
--   Corollary 16 (b): top-$k$ MC-SVM, $A_2\le\frac{54\Lambda\max_i\|x_i\|_2}{\sqrt n}(1+\log_2^{3/2}(\sqrt2n^{3/2}c))$ (given Thm 23)
-- statement:
--   This is part (b) of Corollary 16 of Lei, Dogan, Zhou and Kloft: the covering-number generalization bound for the top-$k$ MC-SVM with the Frobenius ($\ell_{2,2}$) regularizer. It is stated under explicit measurability hypotheses, with the covering-number estimate of Theorem 23 as a hypothesis.
--
--   Let $n,c\ge1$, $1\le k\le c$, $\Lambda>0$, let $D$ be a probability measure on $\mathbb R^d\times\{1,\dots,c\}$, and let $S=((x_1,y_1),\dots,(x_n,y_n))\sim D^n$. The top-$k$ hinge loss (eq. (28)) is
--   $$
--   \Psi^k_y(t)=\max\Big\{0,\ \max_{A\subseteq\{1,\dots,c\},\,|A|=k}\frac1k\sum_{j\in A}\big(\mathbb 1_{y\ne j}+t_j-t_y\big)\Big\},\qquad t\in\mathbb R^c ,
--   $$
--   that is, the positive part of the average of the $k$ largest entries of $(\mathbb 1_{y\ne j}+t_j-t_y)_j$. Consider $H_\Lambda=\{h_w(x)=(\langle w_j,x\rangle)_j:\|w\|_{2,2}\le\Lambda\}$ with losses $\Psi^k_y(h(x))\in[0,B_\Psi]$, $B_\Psi>0$. Let $B(S)=\max_i\|x_i\|_2$, and let $R(S)=\mathfrak R_{nc}(\tilde H_2)$ be the worst-case Rademacher complexity of Proposition 7. Assume the measurability of the losses and of the three suprema, as in Corollary 9, together with the conditions of Theorem 6 for $L=2$:
--   $$
--   \hat B_\Psi\le2e\,\Lambda B(S)\,nc\cdot2,\qquad\log\mathcal N_\infty(\epsilon)\le\frac{16nc\cdot2^2R(S)^2}{\epsilon^2}\log\frac{2e\Lambda B(S)nc\cdot2}{\epsilon}\quad(\epsilon>8R(S)),
--   $$
--   with finite $(\epsilon,\ell_\infty)$-covers of the projected loss class for those $\epsilon$. Then, for $0<\delta<1$, with probability at least $1-\delta$, every $h\in H_\Lambda$ satisfies
--   $$
--   \mathbb E\Psi^k_y(h(x))-\frac1n\sum_i\Psi^k_{y_i}(h(x_i))-3B_\Psi\sqrt{\frac{\log(2/\delta)}{2n}}\le\frac{54\Lambda B(S)}{\sqrt n}\Big(1+\log_2^{3/2}\big(\sqrt2\,n^{3/2}c\big)\Big).
--   $$
--
--   The bound depends on the number of classes only logarithmically, and not on $k$.
--
--   **Formalization Note** The feature map is the identity on $\mathbb R^d$, and the labels are `Fin c`. The top-$k$ sum is written as `Finset.sup'` over `powersetCard k`. The hypotheses are those of the platform theorem `lp_norm_covering_number_data_dependent_bound_measurable` (Corollary 9) at $p=2$, $L=2$.
-- source:
--   Y. Lei, U. Dogan, D.-X. Zhou, M. Kloft, Data-dependent Generalization Bounds for Multi-class Classification, IEEE Trans. Inform. Theory 65(5) (2019); arXiv:1706.09814v2, https://arxiv.org/abs/1706.09814, Section 4.2, Corollary 16 (b), p. 16, with the loss (28) and Example 6, p. 15; via Corollary 9, p. 13 (p = 2)

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory Finset
theorem top_k_mcsvm_covering_number_bound {n c d : ℕ} (hn : 1 ≤ n) (hc : 1 ≤ c)
    (D : Measure (EuclideanSpace ℝ (Fin d) × Fin c)) [IsProbabilityMeasure D]
    (Λ : ℝ) (hΛ : 0 < Λ) (k : ℕ) (hk : 1 ≤ k) (hkc : k ≤ c)
    (BΨ : ℝ) (hBΨ : 0 < BΨ) :
    let hS : (univ.powersetCard k : Finset (Finset (Fin c))).Nonempty :=
      powersetCard_nonempty.2 (by simpa using hkc)
    let Ψ : Fin c → (Fin c → ℝ) → ℝ := fun y t => max 0 ((1 / (k : ℝ)) *
      (univ.powersetCard k).sup' hS (fun A => ∑ j ∈ A, ((if y = j then 0 else 1) + t j - t y)))
    let H : Set (EuclideanSpace ℝ (Fin d) → Fin c → ℝ) :=
      {h | ∃ w : Fin c → EuclideanSpace ℝ (Fin d), (∑ j, ‖w j‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤ Λ ∧
        h = fun x j => inner ℝ (w j) x}
    let B : (Fin n → EuclideanSpace ℝ (Fin d) × Fin c) → ℝ := fun S =>
      univ.sup' ⟨⟨0, hn⟩, mem_univ _⟩ (fun i => ‖(S i).1‖)
    let R : (Fin n → EuclideanSpace ℝ (Fin d) × Fin c) → ℝ := fun S =>
      ⨆ V : Fin n × Fin c → Fin n × Fin c,
        (∑ ε : Fin n × Fin c → Bool,
          ⨆ w : {w : Fin c → EuclideanSpace ℝ (Fin d) // (∑ j, ‖w j‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤ Λ},
            ∑ a, (if ε a then (1 : ℝ) else -1) * inner ℝ (w.1 (V a).2) ((S (V a).1).1)) /
          2 ^ (n * c) / (n * c)
    (∀ h ∈ H, ∀ z : EuclideanSpace ℝ (Fin d) × Fin c, Ψ z.2 (h z.1) ∈ Set.Icc 0 BΨ) →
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
    (∀ (S : Fin n → EuclideanSpace ℝ (Fin d) × Fin c), ∀ h ∈ H,
      Real.sqrt ((1 / n) * ∑ i, Ψ (S i).2 (h (S i).1) ^ 2) ≤
        2 * Real.exp 1 * (Λ * B S) * n * c * 2) →
    (∀ (S : Fin n → EuclideanSpace ℝ (Fin d) × Fin c), ∀ ε > 4 * 2 * R S,
      ∃ C : Finset (Fin n → ℝ), ∀ h ∈ H, ∃ v ∈ C, ∀ i, |Ψ (S i).2 (h (S i).1) - v i| ≤ ε) →
    (∀ (S : Fin n → EuclideanSpace ℝ (Fin d) × Fin c), ∀ ε > 4 * 2 * R S,
      Real.log (sInf {m | ∃ C : Finset (Fin n → ℝ), C.card = m ∧
        ∀ h ∈ H, ∃ v ∈ C, ∀ i, |Ψ (S i).2 (h (S i).1) - v i| ≤ ε} : ℕ) ≤
        16 * n * c * 2 ^ 2 * R S ^ 2 / ε ^ 2 *
          Real.log (2 * Real.exp 1 * (Λ * B S) * n * c * 2 / ε)) →
    ∀ δ : ℝ, 0 < δ → δ < 1 →
    1 - δ ≤ (Measure.pi (fun _ : Fin n => D)
      {S : Fin n → EuclideanSpace ℝ (Fin d) × Fin c | ∀ h ∈ H, (∫ z, Ψ z.2 (h z.1) ∂D) -
        (1 / (n : ℝ)) * ∑ i, Ψ (S i).2 (h (S i).1) -
        3 * BΨ * Real.sqrt (Real.log (2 / δ) / (2 * n)) ≤
        54 * Λ * B S / Real.sqrt n *
          (1 + Real.logb 2 (Real.sqrt 2 * (n : ℝ) ^ (3 / 2 : ℝ) * c) ^ (3 / 2 : ℝ))}).toReal := by sorry

end FoundationsML.MultiClass
