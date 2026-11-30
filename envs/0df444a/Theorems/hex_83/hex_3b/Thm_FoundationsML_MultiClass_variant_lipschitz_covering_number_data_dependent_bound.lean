-- Prove2me | Theorems.hex_83.hex_3b.Thm_FoundationsML_MultiClass_variant_lipschitz_covering_number_data_dependent_bound
-- name    : FoundationsML.MultiClass.variant_lipschitz_covering_number_data_dependent_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:20:32.457068+00:00
-- url     : https://prove2.me/theorems/833b8fa8-4c6e-5d06-b0f7-a4be4bd50ab9
-- title:
--   (29b) for Definition-2 losses: $A_p\le\frac{27(L_1\sqrt c+L_2)\Lambda\max_i\|x_i\|_2c^{1/2-1/\max(2,p)}}{\sqrt n}(1+\log_2^{3/2}(\sqrt2n^{3/2}c))$
-- statement:
--   This is the covering-number bound (29b) of Lei, Dogan, Zhou and Kloft for losses that are only known to be Lipschitz with respect to the paper's variant of the $\ell_2$-norm (Definition 2), as used in the comparison of Section 4.5. It is Corollary 9 with the $\ell_\infty$-Lipschitz constant $L=L_1\sqrt c+L_2$, stated under explicit measurability hypotheses with the covering-number estimate of Theorem 23 as a hypothesis.
--
--   Let $n,c,d\ge1$, $p\ge1$, $\Lambda>0$, let $D$ be a probability measure on $\mathbb R^d\times\{1,\dots,c\}$, and let $S=((x_1,y_1),\dots,(x_n,y_n))\sim D^n$. Let $L_1,L_2\ge0$ with $L_1+L_2>0$, and let $\Psi_y:\mathbb R^c\to\mathbb R$ satisfy
--   $$
--   |\Psi_y(u)-\Psi_y(v)|\le L_1\|u-v\|_2+L_2|u_y-v_y|\qquad(u,v\in\mathbb R^c,\ y\le c).
--   $$
--   Put $L=L_1\sqrt c+L_2$. Consider $H_{p,\Lambda}=\{h_w(x)=(\langle w_j,x\rangle)_j:\|w\|_{2,p}\le\Lambda\}$ with losses $\Psi_y(h(x))\in[0,B_\Psi]$, $B_\Psi>0$. Let $B(S)=\max_i\|x_i\|_2$, and let $R(S)=\mathfrak R_{nc}(\tilde H_p)$ be the worst-case Rademacher complexity of Proposition 7. Assume the measurability of the losses and of the three suprema, as in Corollary 9, together with the conditions of Theorem 6 for this $L$:
--   $$
--   \hat B_\Psi\le2e\,\Lambda B(S)\,ncL,\qquad\log\mathcal N_\infty(\epsilon)\le\frac{16ncL^2R(S)^2}{\epsilon^2}\log\frac{2e\Lambda B(S)ncL}{\epsilon}\quad(\epsilon>4LR(S)),
--   $$
--   with finite $(\epsilon,\ell_\infty)$-covers of the projected loss class for those $\epsilon$. Then, for $0<\delta<1$, with probability at least $1-\delta$, every $h\in H_{p,\Lambda}$ satisfies
--   $$
--   \mathbb E\Psi_y(h(x))-\frac1n\sum_i\Psi_{y_i}(h(x_i))-3B_\Psi\sqrt{\frac{\log(2/\delta)}{2n}}\le\frac{27\,(L_1\sqrt c+L_2)\,\Lambda B(S)\,c^{\frac12-\frac1{\max(2,p)}}}{\sqrt n}\Big(1+\log_2^{3/2}\big(\sqrt2\,n^{3/2}c\big)\Big).
--   $$
--
--   Compared with the Gaussian-complexity bound (29a), whose dominant term is $L_1c\,G_{\tilde S}(\tilde H)$, a loss whose only available $\ell_\infty$-constant is $L_1\sqrt c+L_2$ gains nothing beyond logarithmic factors from this route. The covering-number approach improves on (29a) by a factor $\sqrt c$ only when the loss has an $\ell_\infty$-constant of the same order as $L_1$, as in Examples 1 and 2. This is the trade-off described in Section 4.5.
--
--   **Formalization Note** The hypotheses are those of the platform theorem `lp_norm_covering_number_data_dependent_bound_measurable` (Corollary 9) with $L=L_1\sqrt c+L_2$.
-- source:
--   Y. Lei, U. Dogan, D.-X. Zhou, M. Kloft, Data-dependent Generalization Bounds for Multi-class Classification, IEEE Trans. Inform. Theory 65(5) (2019); arXiv:1706.09814v2, https://arxiv.org/abs/1706.09814, Section 4.5, eq. (29b) and the discussion on p. 19 (||t||_2 <= sqrt(c)||t||_inf), via Corollary 9, p. 13, and Definition 2, p. 9

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory Finset
theorem variant_lipschitz_covering_number_data_dependent_bound {n c d : ℕ} (hn : 1 ≤ n) (hc : 1 ≤ c)
    (D : Measure (EuclideanSpace ℝ (Fin d) × Fin c)) [IsProbabilityMeasure D]
    (p Λ : ℝ) (hp : 1 ≤ p) (hΛ : 0 < Λ)
    (Ψ : Fin c → (Fin c → ℝ) → ℝ) (L1 L2 : ℝ) (hL1 : 0 ≤ L1) (hL2 : 0 ≤ L2) (hL12 : 0 < L1 + L2)
    (hΨ : ∀ y u v, |Ψ y u - Ψ y v| ≤ L1 * Real.sqrt (∑ j, (u j - v j) ^ 2) + L2 * |u y - v y|)
    (BΨ : ℝ) (hBΨ : 0 < BΨ) :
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
        2 * Real.exp 1 * (Λ * B S) * n * c * (L1 * Real.sqrt c + L2)) →
    (∀ (S : Fin n → EuclideanSpace ℝ (Fin d) × Fin c), ∀ ε > 4 * (L1 * Real.sqrt c + L2) * R S,
      ∃ C : Finset (Fin n → ℝ), ∀ h ∈ H, ∃ v ∈ C, ∀ i, |Ψ (S i).2 (h (S i).1) - v i| ≤ ε) →
    (∀ (S : Fin n → EuclideanSpace ℝ (Fin d) × Fin c), ∀ ε > 4 * (L1 * Real.sqrt c + L2) * R S,
      Real.log (sInf {m | ∃ C : Finset (Fin n → ℝ), C.card = m ∧
        ∀ h ∈ H, ∃ v ∈ C, ∀ i, |Ψ (S i).2 (h (S i).1) - v i| ≤ ε} : ℕ) ≤
        16 * n * c * (L1 * Real.sqrt c + L2) ^ 2 * R S ^ 2 / ε ^ 2 *
          Real.log (2 * Real.exp 1 * (Λ * B S) * n * c * (L1 * Real.sqrt c + L2) / ε)) →
    ∀ δ : ℝ, 0 < δ → δ < 1 →
    1 - δ ≤ (Measure.pi (fun _ : Fin n => D)
      {S : Fin n → EuclideanSpace ℝ (Fin d) × Fin c | ∀ h ∈ H, (∫ z, Ψ z.2 (h z.1) ∂D) -
        (1 / (n : ℝ)) * ∑ i, Ψ (S i).2 (h (S i).1) -
        3 * BΨ * Real.sqrt (Real.log (2 / δ) / (2 * n)) ≤
        27 * (L1 * Real.sqrt c + L2) * Λ * B S * (c : ℝ) ^ (1 / 2 - 1 / max 2 p) / Real.sqrt n *
          (1 + Real.logb 2 (Real.sqrt 2 * (n : ℝ) ^ (3 / 2 : ℝ) * c) ^ (3 / 2 : ℝ))}).toReal := by sorry

end FoundationsML.MultiClass
