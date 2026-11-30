-- Prove2me | Theorems.hex_63.hex_b7.Thm_FoundationsML_MultiClass_lp_norm_covering_number_data_dependent_bound_measurable
-- name    : FoundationsML.MultiClass.lp_norm_covering_number_data_dependent_bound_measurable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:17:02.793869+00:00
-- url     : https://prove2.me/theorems/63b72823-f991-594d-9c4c-c22066269396
-- title:
--   Corollary 9: $A_p\le\frac{27L\Lambda\max_i\|x_i\|_2c^{1/2-1/\max(2,p)}}{\sqrt n}(1+\log_2^{3/2}(\sqrt2n^{3/2}c))$ w.p. $1-\delta$ (given Thm 23 covering bound)
-- statement:
--   This is Corollary 9 of Lei, Dogan, Zhou and Kloft: the covering-number-based generalization bound for $\ell_p$-norm regularized multi-class predictors with losses that are Lipschitz with respect to the $\ell_\infty$-norm. Its dependence on the number of classes, $c^{1/2-1/\max(2,p)}$, is much milder than that of the Gaussian-complexity bound. It is stated under explicit measurability hypotheses, with the covering-number estimate of Theorem 23 as a hypothesis.
--
--   Let $n,c,d\ge1$, $p\ge1$, $\Lambda>0$, and let $D$ be a probability measure on $\mathbb R^d\times\{1,\dots,c\}$; let $S=((x_1,y_1),\dots,(x_n,y_n))\sim D^n$. The hypothesis space is
--   $$
--   H_{p,\Lambda}=\{h_w(x)=(\langle w_j,x\rangle)_{j=1}^c:\ \|w\|_{2,p}\le\Lambda\}.
--   $$
--   Let $\Psi_y:\mathbb R^c\to\mathbb R$ be $L$-Lipschitz with respect to $\|\cdot\|_\infty$, $L>0$, with losses $\Psi_y(h(x))\in[0,B_\Psi]$, $B_\Psi>0$. Write $B(S)=\max_i\|x_i\|_2$, and let
--   $$
--   R(S)=\mathfrak R_{nc}(\tilde H_p)=\max_{v_1,\dots,v_{nc}\in\tilde S}\ \mathbb E_\epsilon\sup_{\|w\|_{2,p}\le\Lambda}\frac1{nc}\sum_{a=1}^{nc}\epsilon_a\langle w,v_a\rangle
--   $$
--   be the worst-case Rademacher complexity of the linear class $\tilde H_p$ on the enlarged set $\tilde S=\{\tilde\phi_j(x_i)\}$ of eq. (9), as in Proposition 7. Assume:
--
--   1. the losses are measurable, and the suprema over $H_{p,\Lambda}$ of the empirical deviation, the ghost-sample difference and the Rademacher sums are measurable in the samples;
--   2. $\hat B_\Psi\le2e\hat BncL$ with $\hat B=\Lambda B(S)$, i.e. $n^{-1/2}(\sum_i\Psi_{y_i}(h(x_i))^2)^{1/2}\le2e\Lambda B(S)ncL$ for all $h$;
--   3. (Theorem 23) for every $\epsilon>4LR(S)$ the projected loss class has a finite $(\epsilon,\ell_\infty)$-cover, and
--   $$
--   \log\mathcal N_\infty(\epsilon)\le\frac{16ncL^2R(S)^2}{\epsilon^2}\log\frac{2e\Lambda B(S)ncL}{\epsilon}.
--   $$
--
--   Then for $0<\delta<1$, with probability at least $1-\delta$, every $h\in H_{p,\Lambda}$ satisfies
--   $$
--   \mathbb E\Psi_y(h(x))-\frac1n\sum_i\Psi_{y_i}(h(x_i))-3B_\Psi\sqrt{\frac{\log(2/\delta)}{2n}}\le\frac{27L\Lambda B(S)\,c^{\frac12-\frac1{\max(2,p)}}}{\sqrt n}\Big(1+\log_2^{3/2}\big(\sqrt2\,n^{3/2}c\big)\Big).
--   $$
--   The left-hand side, maximized over $h$, is $A_p$ of eq. (5).
--
--   **Formalization Note** The feature map is the identity on $\mathbb R^d$, and $\hat B$ is replaced by its upper bound $\Lambda\max_i\|x_i\|_2$ from the proof of Corollary 9. Hypotheses 2–3 with the actual $\hat B$ imply those stated. The quantity $R(S)$ is the expression of the platform theorem `lp_norm_worst_case_rademacher_complexity_bounds` (Proposition 7), maximized over the choices $V$ of points from $\tilde S$. The constant $\sqrt2\,n^{3/2}c$ requires the sharp form of Theorem 5 that its proof gives (`worst_case_rademacher_bound_from_covering_numbers_sharp`). Inserting the printed Theorem 6, with $2\hat Bn\sqrt c/R$ in the logarithm, would give $2\sqrt2\,n^{3/2}c$.
-- source:
--   Y. Lei, U. Dogan, D.-X. Zhou, M. Kloft, Data-dependent Generalization Bounds for Multi-class Classification, IEEE Trans. Inform. Theory 65(5) (2019); arXiv:1706.09814v2, https://arxiv.org/abs/1706.09814, Section 3.4, Corollary 9, p. 13; proof in Section 6.2 (Proof of Corollary 9), p. 31, from Theorem 6, Proposition 7 (eq. (18)), eq. (36) and Theorem 23 (p. 29)

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory Finset
theorem lp_norm_covering_number_data_dependent_bound_measurable {n c d : ℕ} (hn : 1 ≤ n) (hc : 1 ≤ c)
    (D : Measure (EuclideanSpace ℝ (Fin d) × Fin c)) [IsProbabilityMeasure D]
    (p Λ : ℝ) (hp : 1 ≤ p) (hΛ : 0 < Λ)
    (Ψ : Fin c → (Fin c → ℝ) → ℝ) (L : ℝ) (hL : 0 < L)
    (hlip : ∀ y u v, |Ψ y u - Ψ y v| ≤ L * univ.sup' ⟨⟨0, hc⟩, mem_univ _⟩ (fun j => |u j - v j|))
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
        2 * Real.exp 1 * (Λ * B S) * n * c * L) →
    (∀ (S : Fin n → EuclideanSpace ℝ (Fin d) × Fin c), ∀ ε > 4 * L * R S,
      ∃ C : Finset (Fin n → ℝ), ∀ h ∈ H, ∃ v ∈ C, ∀ i, |Ψ (S i).2 (h (S i).1) - v i| ≤ ε) →
    (∀ (S : Fin n → EuclideanSpace ℝ (Fin d) × Fin c), ∀ ε > 4 * L * R S,
      Real.log (sInf {m | ∃ C : Finset (Fin n → ℝ), C.card = m ∧
        ∀ h ∈ H, ∃ v ∈ C, ∀ i, |Ψ (S i).2 (h (S i).1) - v i| ≤ ε} : ℕ) ≤
        16 * n * c * L ^ 2 * R S ^ 2 / ε ^ 2 *
          Real.log (2 * Real.exp 1 * (Λ * B S) * n * c * L / ε)) →
    ∀ δ : ℝ, 0 < δ → δ < 1 →
    1 - δ ≤ (Measure.pi (fun _ : Fin n => D)
      {S : Fin n → EuclideanSpace ℝ (Fin d) × Fin c | ∀ h ∈ H, (∫ z, Ψ z.2 (h z.1) ∂D) -
        (1 / (n : ℝ)) * ∑ i, Ψ (S i).2 (h (S i).1) -
        3 * BΨ * Real.sqrt (Real.log (2 / δ) / (2 * n)) ≤
        27 * L * Λ * B S * (c : ℝ) ^ (1 / 2 - 1 / max 2 p) / Real.sqrt n *
          (1 + Real.logb 2 (Real.sqrt 2 * (n : ℝ) ^ (3 / 2 : ℝ) * c) ^ (3 / 2 : ℝ))}).toReal := by sorry

end FoundationsML.MultiClass
