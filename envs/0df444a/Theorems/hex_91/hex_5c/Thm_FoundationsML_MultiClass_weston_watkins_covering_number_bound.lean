-- Prove2me | Theorems.hex_91.hex_5c.Thm_FoundationsML_MultiClass_weston_watkins_covering_number_bound
-- name    : FoundationsML.MultiClass.weston_watkins_covering_number_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:41:34.841383+00:00
-- url     : https://prove2.me/theorems/915cffd7-1289-58f3-a973-337bf149dc46
-- title:
--   Corollary 13 (b): the Weston–Watkins MC-SVM, $A_p\le\frac{54L_\ell c\Lambda\max_i\|x_i\|_2c^{1/2-1/\max(2,p)}}{\sqrt n}(1+\log_2^{3/2}(\sqrt2n^{3/2}c))$ (given Thm 23)
-- statement:
--   This is part (b) of Corollary 13 of Lei, Dogan, Zhou and Kloft, the covering-number generalization bound for the Weston–Watkins MC-SVM, stated for $\ell_p$-norm regularized linear hypotheses (the paper's case is $p=2$). It is stated under explicit measurability hypotheses, with the covering-number estimate of Theorem 23 as a hypothesis.
--
--   Let $\ell:\mathbb R\to\mathbb R$ be non-increasing and $L_\ell$-Lipschitz, $L_\ell>0$, and let $c\ge2$. The loss (eq. (25)) is
--   $$
--   \tilde\Psi^\ell_y(t)=\sum_{j=1}^c\ell(t_y-t_j),\qquad t\in\mathbb R^c .
--   $$
--
--   Let $n,d\ge1$, $p\ge1$, $\Lambda>0$, let $D$ be a probability measure on $\mathbb R^d\times\{1,\dots,c\}$, and let $S=((x_1,y_1),\dots,(x_n,y_n))\sim D^n$. Consider $H_{p,\Lambda}=\{h_w(x)=(\langle w_j,x\rangle)_j:\|w\|_{2,p}\le\Lambda\}$ with losses $\Psi_y(h(x))\in[0,B_\Psi]$, $B_\Psi>0$. Let $B(S)=\max_i\|x_i\|_2$, and let $R(S)=\mathfrak R_{nc}(\tilde H_p)$ be the worst-case Rademacher complexity of Proposition 7. Assume the measurability of the losses and of the three suprema, as in Corollary 9, together with the conditions of Theorem 6 for $L=2L_\ell c$:
--   $$
--   \hat B_\Psi\le2e\,\Lambda B(S)\,nc\,L,\qquad\log\mathcal N_\infty(\epsilon)\le\frac{16ncL^2R(S)^2}{\epsilon^2}\log\frac{2e\Lambda B(S)ncL}{\epsilon}\quad(\epsilon>4LR(S)),
--   $$
--   with finite $(\epsilon,\ell_\infty)$-covers of the projected loss class for those $\epsilon$. Then, for $0<\delta<1$, with probability at least $1-\delta$, every $h\in H_{p,\Lambda}$ satisfies
--   $$
--   \mathbb E\Psi_y(h(x))-\frac1n\sum_i\Psi_{y_i}(h(x_i))-3B_\Psi\sqrt{\frac{\log(2/\delta)}{2n}}\le\frac{54L_\ell c\,\Lambda\,B(S)\,c^{\frac12-\frac1{\max(2,p)}}}{\sqrt n}\Big(1+\log_2^{3/2}\big(\sqrt2\,n^{3/2}c\big)\Big).
--   $$
--   For $p\le2$ (in particular for the Frobenius regularizer $\|w\|_{2,2}$ of the paper), $c^{1/2-1/\max(2,p)}=1$ and the right-hand side is the printed bound $54L_\ell c\,\Lambda\max_i\|x_i\|_2\,n^{-1/2}(1+\log_2^{3/2}(\sqrt2n^{3/2}c))$.
--
--   **Formalization Note** The feature map is the identity on $\mathbb R^d$, and the labels are `Fin c`. The loss is defined on all of $\mathbb R^c$; the paper's restriction of $t$ to a subspace is not needed for the Lipschitz estimate.
-- source:
--   Y. Lei, U. Dogan, D.-X. Zhou, M. Kloft, Data-dependent Generalization Bounds for Multi-class Classification, IEEE Trans. Inform. Theory 65(5) (2019); arXiv:1706.09814v2, https://arxiv.org/abs/1706.09814, Section 4.1, Corollary 13 (b), p. 15, from Example 3 (eq. (25)), p. 14, and Corollary 9, p. 13

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory Finset
theorem weston_watkins_covering_number_bound {n c d : ℕ} (hn : 1 ≤ n) (hc : 2 ≤ c)
    (D : Measure (EuclideanSpace ℝ (Fin d) × Fin c)) [IsProbabilityMeasure D]
    (p Λ : ℝ) (hp : 1 ≤ p) (hΛ : 0 < Λ)
    (ℓ : ℝ → ℝ) (Lℓ : ℝ) (hLℓ : 0 < Lℓ) (hanti : Antitone ℓ)
    (hlipℓ : ∀ a b, |ℓ a - ℓ b| ≤ Lℓ * |a - b|)
    (BΨ : ℝ) (hBΨ : 0 < BΨ) :
    let Ψ : Fin c → (Fin c → ℝ) → ℝ := fun y t => ∑ j, ℓ (t y - t j)
    let H : Set (EuclideanSpace ℝ (Fin d) → Fin c → ℝ) :=
      {h | ∃ w : Fin c → EuclideanSpace ℝ (Fin d), (∑ j, ‖w j‖ ^ p) ^ (1 / p) ≤ Λ ∧
        h = fun x j => inner ℝ (w j) x}
    let B : (Fin n → EuclideanSpace ℝ (Fin d) × Fin c) → ℝ := fun S =>
      univ.sup' ⟨⟨0, hn⟩, mem_univ _⟩ (fun i => ‖(S i).1‖)
    let R : (Fin n → EuclideanSpace ℝ (Fin d) × Fin c) → ℝ := fun S =>
      ⨆ V : Fin n × Fin c → Fin n × Fin c,
        (∑ ε : Fin n × Fin c → Bool,
          ⨆ w : {w : Fin c → EuclideanSpace ℝ (Fin d) // (∑ j, ‖w j‖ ^ p) ^ (1 / p) ≤ Λ},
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
        2 * Real.exp 1 * (Λ * B S) * n * c * (2 * Lℓ * c)) →
    (∀ (S : Fin n → EuclideanSpace ℝ (Fin d) × Fin c), ∀ ε > 4 * (2 * Lℓ * c) * R S,
      ∃ C : Finset (Fin n → ℝ), ∀ h ∈ H, ∃ v ∈ C, ∀ i, |Ψ (S i).2 (h (S i).1) - v i| ≤ ε) →
    (∀ (S : Fin n → EuclideanSpace ℝ (Fin d) × Fin c), ∀ ε > 4 * (2 * Lℓ * c) * R S,
      Real.log (sInf {m | ∃ C : Finset (Fin n → ℝ), C.card = m ∧
        ∀ h ∈ H, ∃ v ∈ C, ∀ i, |Ψ (S i).2 (h (S i).1) - v i| ≤ ε} : ℕ) ≤
        16 * n * c * (2 * Lℓ * c) ^ 2 * R S ^ 2 / ε ^ 2 *
          Real.log (2 * Real.exp 1 * (Λ * B S) * n * c * (2 * Lℓ * c) / ε)) →
    ∀ δ : ℝ, 0 < δ → δ < 1 →
    1 - δ ≤ (Measure.pi (fun _ : Fin n => D)
      {S : Fin n → EuclideanSpace ℝ (Fin d) × Fin c | ∀ h ∈ H, (∫ z, Ψ z.2 (h z.1) ∂D) -
        (1 / (n : ℝ)) * ∑ i, Ψ (S i).2 (h (S i).1) -
        3 * BΨ * Real.sqrt (Real.log (2 / δ) / (2 * n)) ≤
        54 * Lℓ * c * Λ * B S * (c : ℝ) ^ (1 / 2 - 1 / max 2 p) / Real.sqrt n *
          (1 + Real.logb 2 (Real.sqrt 2 * (n : ℝ) ^ (3 / 2 : ℝ) * c) ^ (3 / 2 : ℝ))}).toReal := by sorry

end FoundationsML.MultiClass
