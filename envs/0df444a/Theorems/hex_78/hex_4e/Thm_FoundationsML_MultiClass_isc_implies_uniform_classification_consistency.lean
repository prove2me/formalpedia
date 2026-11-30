-- Prove2me | Theorems.hex_78.hex_4e.Thm_FoundationsML_MultiClass_isc_implies_uniform_classification_consistency
-- name    : FoundationsML.MultiClass.isc_implies_uniform_classification_consistency
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T05:16:00.583541+00:00
-- url     : https://prove2.me/theorems/784ed22e-fcf9-5fe9-b452-11d5098939a0
-- title:
--   ISC implies consistency: small excess surrogate risk $\Rightarrow$ small excess classification error, uniformly over distributions (Zhang, Thm 3)
-- statement:
--   This is Theorem 3 of Zhang (*Statistical analysis of some multi-category large margin classification methods*, JMLR 5, 2004, Section 3): an infinite-sample-consistent (ISC) surrogate is consistent, uniformly over all data distributions. Approximately minimizing the expected surrogate risk forces the cost-weighted classification error of the argmax rule to approach the Bayes error.
--
--   **Setting.** Let $\Psi_1,\dots,\Psi_K$ be surrogate losses on a nonempty set $\Omega\subseteq\mathbb R^K$, bounded below, and let $a\in\mathbb R^K$ be class costs. Write $W(q,f)=\sum_kq_k\Psi_k(f)$ and $W^\ast(q)=\inf_{f\in\Omega}W(q,f)$. Assume the second ISC condition (Definition 1): for every probability vector $q$ and every label $c$ with $a_cq_c<a_kq_k$ for some $k$,
--   $$
--   W^\ast(q)<\inf\{W(q,f):f\in\Omega,\ f_c=\max_kf_k\}.
--   $$
--   For a probability space $(\mathcal X,\mu)$, let $\eta(x)\in\Lambda_K$ be the conditional class probabilities and $f:\mathcal X\to\Omega$ a predictor. Let $T$ select an argmax: $g_k\le g_{T(g)}$ for all $k$. The excess cost-weighted classification error of the rule $T\circ f$ over the Bayes rule (4) is
--   $$
--   \ell(T(f))-\ell_B=\int\Big(\max_ka_k\eta_k(x)-a_{T(f(x))}\eta_{T(f(x))}(x)\Big)d\mu(x).
--   $$
--
--   **Statement.** For every $\varepsilon_1>0$ there is $\varepsilon_2>0$, depending only on $\Psi$, $\Omega$ and $a$, such that for every probability space, every $\eta$, every $f$ with values in $\Omega$, and every argmax selector $T$:
--   $$
--   \int\big(W(\eta(x),f(x))-W^\ast(\eta(x))\big)\,d\mu(x)\le\varepsilon_2
--   \quad\Longrightarrow\quad
--   \ell(T(f))-\ell_B\le\varepsilon_1 .
--   $$
--
--   The hypothesis compares $f$ with the pointwise optimal risk. This is implied by Zhang's hypothesis $\mathbb E\,\Psi_Y(f(X))\le\inf_{f'}\mathbb E\,\Psi_Y(f'(X))+\varepsilon_2$, because $\inf_{f'}\mathbb E\,W(\eta,f')\ge\mathbb E\,W^\ast(\eta)$.
--
--   **Formalization Note.** The surrogate excess is assumed integrable. The classification term is a Bochner integral of a bounded function. Zhang's continuity condition on $\Psi$ is not needed. The proof reduces to the uniform calibration gap (Lemma 28), imported from the platform, and replaces Zhang's route through Proposition 25 and Corollary 26 with a direct pointwise linear bound.
-- source:
--   Zhang, Statistical Analysis of Some Multi-Category Large Margin Classification Methods, JMLR 5 (2004) 1225-1251, https://www.jmlr.org/papers/volume5/zhang04b/zhang04b.pdf, Section 3, Definition 1 and Theorem 3 (proof in Appendix B via Lemma 28); loss (3), Bayes rule (4), decision rule (5), W in (8)

import Mathlib

namespace FoundationsML.MultiClass

open Finset MeasureTheory

theorem isc_implies_uniform_classification_consistency {K : ℕ} (hK : 0 < K) (Ψ : Fin K → (Fin K → ℝ) → ℝ) (Ω : Set (Fin K → ℝ))
    (hΩ : Ω.Nonempty) (B : ℝ) (hB : ∀ c, ∀ f ∈ Ω, B ≤ Ψ c f) (a : Fin K → ℝ)
    (hISC : ∀ q : Fin K → ℝ, (∀ c, 0 ≤ q c) → ∑ c, q c = 1 → ∀ c, (∃ k, a c * q c < a k * q k) →
      sInf ((fun f => ∑ k, q k * Ψ k f) '' Ω) <
        sInf ((fun f => ∑ k, q k * Ψ k f) '' {f | f ∈ Ω ∧ ∀ k, f k ≤ f c})) :
    ∀ ε₁ > 0, ∃ ε₂ > 0, ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
      (η : X → Fin K → ℝ) (f : X → Fin K → ℝ) (T : (Fin K → ℝ) → Fin K),
      (∀ x c, 0 ≤ η x c) → (∀ x, ∑ c, η x c = 1) → (∀ x, f x ∈ Ω) →
      (∀ (g : Fin K → ℝ) (k : Fin K), g k ≤ g (T g)) →
      Integrable (fun x => ∑ k, η x k * Ψ k (f x) - sInf ((fun g => ∑ k, η x k * Ψ k g) '' Ω)) μ →
      ∫ x, (∑ k, η x k * Ψ k (f x) - sInf ((fun g => ∑ k, η x k * Ψ k g) '' Ω)) ∂μ ≤ ε₂ →
      ∫ x, (univ.sup' (univ_nonempty_iff.2 ⟨⟨0, hK⟩⟩) (fun k => a k * η x k) -
        a (T (f x)) * η x (T (f x))) ∂μ ≤ ε₁ := by sorry

end FoundationsML.MultiClass
