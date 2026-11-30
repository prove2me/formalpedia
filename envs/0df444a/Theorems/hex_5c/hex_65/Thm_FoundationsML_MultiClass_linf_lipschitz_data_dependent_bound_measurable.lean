-- Prove2me | Theorems.hex_5c.hex_65.Thm_FoundationsML_MultiClass_linf_lipschitz_data_dependent_bound_measurable
-- name    : FoundationsML.MultiClass.linf_lipschitz_data_dependent_bound_measurable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:08:23.704678+00:00
-- url     : https://prove2.me/theorems/5c6545b5-8892-599e-a90b-534780e8a70e
-- title:
--   Theorem 6: $A_\tau\le27L\sqrt c\,\mathfrak R_{nc}(\tilde H_\tau)(1+\log_2^{3/2}\frac{2\hat Bn\sqrt c}{\mathfrak R_{nc}})$ w.p. $1-\delta$ (measurable suprema)
-- statement:
--   This is Theorem 6 of Lei, Dogan, Zhou and Kloft, the data-dependent generalization bound for multi-class losses that are Lipschitz with respect to the $\ell_\infty$-norm. It is stated here under explicit measurability hypotheses on the suprema involved, which the paper assumes implicitly.
--
--   Let $(\mathcal Z,D)$ be a probability space and $S=(z_1,\dots,z_n)\sim D^n$ an i.i.d. sample. Let $\mathcal G$ be a nonempty class of measurable loss functions $g:\mathcal Z\to[0,B_\Psi]$, $B_\Psi>0$. In the paper $g(x,y)=\Psi_y(h_w(x))$ for $h_w\in H_\tau$, so $\mathcal G=F_{\tau,\Lambda}$. Let $n,c\ge1$, $L>0$ and $\delta\in(0,1)$. For every sample $S$ let $R(S)>0$ and $\hat B(S)\ge0$ be numbers (in the paper, $R(S)=\mathfrak R_{nc}(\tilde H_\tau)$ and $\hat B$ are computed from the sample). Assume, for every sample $S$:
--
--   1. $n^{-1/2}\big(\sum_ig(z_i)^2\big)^{1/2}\le2e\hat B(S)ncL$ for all $g\in\mathcal G$ (the condition $\hat B_\Psi\le2e\hat BncL$);
--   2. for every $\epsilon>4LR(S)$ the projection $\{(g(z_i))_{i\le n}:g\in\mathcal G\}$ has a finite $(\epsilon,\ell_\infty)$-cover, and its covering number satisfies
--   $$
--   \log\mathcal N_\infty(\epsilon,\mathcal G,S)\le\frac{16ncL^2R(S)^2}{\epsilon^2}\log\frac{2e\hat B(S)ncL}{\epsilon},
--   $$
--   which is the conclusion of the paper's Theorem 23.
--
--   Assume also that the maps $S\mapsto\sup_{g}\big(\mathbb E g-\frac1n\sum_ig(z_i)\big)$, $(S,S')\mapsto\sup_g\frac1n\sum_i(g(z_i')-g(z_i))$ and $S\mapsto\sup_g\frac1n\sum_i\sigma_ig(z_i)$ (for every sign vector $\sigma$) are measurable. Then, with probability at least $1-\delta$ over $S$, every $g\in\mathcal G$ satisfies
--   $$
--   \mathbb E_Dg-\frac1n\sum_{i=1}^ng(z_i)-3B_\Psi\sqrt{\frac{\log(2/\delta)}{2n}}\ \le\ 27L\sqrt c\,R(S)\Big(1+\log_2^{3/2}\frac{2\hat B(S)n\sqrt c}{R(S)}\Big).
--   $$
--   The left-hand side is the quantity whose supremum over $\mathcal G$ is $A_\tau$ in eq. (5) of the paper.
--
--   The bound depends on the number of classes only through $\sqrt c\,\mathfrak R_{nc}(\tilde H_\tau)$ and logarithmic factors. Inserting the bounds on $\mathfrak R_{nc}(\tilde H_\tau)$ from Propositions 7 and 8 gives Corollaries 9 and 10.
--
--   **Formalization Note** The covering number is `sInf` of achievable cover sizes. The three measurability hypotheses are those of the platform theorem `rademacher_bound_empirical_measurable_suprema`, which supplies eq. (36) of the paper. They are needed because a supremum over an uncountable class need not be measurable.
-- source:
--   Y. Lei, U. Dogan, D.-X. Zhou, M. Kloft, Data-dependent Generalization Bounds for Multi-class Classification, IEEE Trans. Inform. Theory 65(5) (2019); arXiv:1706.09814v2, https://arxiv.org/abs/1706.09814, Section 3.4, Theorem 6, p. 12, with A_tau as in eq. (5), p. 9; proof in Section 6.2 (Proof of Theorem 6, p. 31) from eq. (36), p. 25, and Theorem 5

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory Finset
theorem linf_lipschitz_data_dependent_bound_measurable {Z : Type} [MeasurableSpace Z] (D : Measure Z) [IsProbabilityMeasure D]
    (G : Set (Z → ℝ)) (hGne : G.Nonempty) (BΨ : ℝ) (hBΨ : 0 < BΨ)
    (hGb : ∀ g ∈ G, ∀ z, g z ∈ Set.Icc (0 : ℝ) BΨ) (hGm : ∀ g ∈ G, Measurable g)
    {n c : ℕ} (hn : 1 ≤ n) (hc : 1 ≤ c)
    (hΦ : Measurable (fun S : Fin n → Z =>
      sSup ((fun g : Z → ℝ => (∫ z, g z ∂D) - (1 / (n : ℝ)) * ∑ i, g (S i)) '' G)))
    (hghost : Measurable (fun W : (Fin n → Z) × (Fin n → Z) =>
      sSup ((fun g : Z → ℝ => (1 / (n : ℝ)) * ∑ i, (g (W.2 i) - g (W.1 i))) '' G)))
    (hrad : ∀ σ : Fin n → Bool, Measurable (fun S : Fin n → Z =>
      sSup ((fun g : Z → ℝ => (1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * g (S i)) '' G)))
    (L : ℝ) (hL : 0 < L) (R Bh : (Fin n → Z) → ℝ) (hR : ∀ S, 0 < R S) (hBh : ∀ S, 0 ≤ Bh S)
    (hBpsi : ∀ S : Fin n → Z, ∀ g ∈ G,
      Real.sqrt ((1 / n) * ∑ i, g (S i) ^ 2) ≤ 2 * Real.exp 1 * Bh S * n * c * L)
    (hcov : ∀ S : Fin n → Z, ∀ ε > 4 * L * R S,
      ∃ C : Finset (Fin n → ℝ), ∀ g ∈ G, ∃ v ∈ C, ∀ i, |g (S i) - v i| ≤ ε)
    (hlog : ∀ S : Fin n → Z,
      let Ncov : ℝ → ℕ := fun δ => sInf {m | ∃ C : Finset (Fin n → ℝ), C.card = m ∧
        ∀ g ∈ G, ∃ v ∈ C, ∀ i, |g (S i) - v i| ≤ δ}
      ∀ ε > 4 * L * R S, Real.log (Ncov ε) ≤
        16 * n * c * L ^ 2 * R S ^ 2 / ε ^ 2 * Real.log (2 * Real.exp 1 * Bh S * n * c * L / ε))
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ (Measure.pi (fun _ : Fin n => D)
      {S : Fin n → Z | ∀ g ∈ G, (∫ z, g z ∂D) - (1 / (n : ℝ)) * ∑ i, g (S i)
        - 3 * BΨ * Real.sqrt (Real.log (2 / δ) / (2 * n)) ≤
        27 * L * Real.sqrt c * R S * (1 + Real.logb 2 (2 * Bh S * n * Real.sqrt c / R S) ^ (3 / 2 : ℝ))}).toReal := by sorry

end FoundationsML.MultiClass
