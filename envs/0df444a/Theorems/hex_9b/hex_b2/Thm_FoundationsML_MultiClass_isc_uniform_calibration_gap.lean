-- Prove2me | Theorems.hex_9b.hex_b2.Thm_FoundationsML_MultiClass_isc_uniform_calibration_gap
-- name    : FoundationsML.MultiClass.isc_uniform_calibration_gap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T05:01:14.196857+00:00
-- url     : https://prove2.me/theorems/9bb25659-0a71-5c6c-8acb-e29c686ccb9c
-- title:
--   ISC implies a uniform calibration gap: $\varepsilon$-suboptimal predictions cost $\ge\delta(\varepsilon)$ surrogate risk (Zhang, Lemma 28)
-- statement:
--   This is Lemma 28 of Zhang (*Statistical analysis of some multi-category large margin classification methods*, JMLR 5, 2004, Appendix B): the infinite-sample consistency (ISC) condition, which is a pointwise strict inequality, automatically holds with a uniform margin. It is the step that turns ISC into Zhang's distribution-free consistency result, Theorem 3.
--
--   **Setting.** Let $\Psi_1,\dots,\Psi_K$ be per-class surrogate losses on a nonempty set $\Omega\subseteq\mathbb R^K$, bounded below by a constant $B$. Let $a\in\mathbb R^K$ be class costs. For $q$ in the simplex $\Lambda_K$, write
--   $$
--   W(q,f)=\sum_kq_k\Psi_k(f),\qquad W^\ast(q)=\inf_{f\in\Omega}W(q,f).
--   $$
--   Assume the second ISC condition: for every $q\in\Lambda_K$ and every label $c$ with $a_cq_c<a_kq_k$ for some $k$,
--   $$
--   W^\ast(q)<\inf\Big\{W(q,f):f\in\Omega,\ f_c=\max_kf_k\Big\}.
--   $$
--
--   **Statement.** For every $\varepsilon>0$ there is $\delta>0$ with the following property. Let $q\in\Lambda_K$ and let $c$ be a label with $a_cq_c+\varepsilon\le a_kq_k$ for some $k$. Then every $f\in\Omega$ with $f_c=\max_kf_k$ satisfies
--   $$
--   W(q,f)\ \ge\ W^\ast(q)+\delta .
--   $$
--
--   So predicting a label whose weighted probability is at least $\varepsilon$ below the best costs at least a fixed amount $\delta(\varepsilon)$ of excess surrogate risk, uniformly over all conditional distributions $q$. In the notation of Zhang's Appendix A, $\Delta H(\varepsilon)>0$ for every $\varepsilon>0$, and Corollary 26 then gives Theorem 3.
--
--   **Formalization Note.** Infima are `sInf` of image sets, the condition $f_c=\sup_kf_k$ is written $\forall k,\ f_k\le f_c$, and the simplex is $\{q:q_c\ge0,\ \sum_cq_c=1\}$. The proof uses the continuity of the optimal risk (Lemma 27), imported from the platform.
-- source:
--   Zhang, Statistical Analysis of Some Multi-Category Large Margin Classification Methods, JMLR 5 (2004) 1225-1251, https://www.jmlr.org/papers/volume5/zhang04b/zhang04b.pdf, Appendix B, Lemma 28, Eq. (20), using Lemma 27 and Definition 1 (ISC)

import Mathlib

namespace FoundationsML.MultiClass

open Finset

theorem isc_uniform_calibration_gap {K : ℕ} (Ψ : Fin K → (Fin K → ℝ) → ℝ) (Ω : Set (Fin K → ℝ)) (hΩ : Ω.Nonempty)
    (B : ℝ) (hB : ∀ c, ∀ f ∈ Ω, B ≤ Ψ c f) (a : Fin K → ℝ)
    (hISC : ∀ q : Fin K → ℝ, (∀ c, 0 ≤ q c) → ∑ c, q c = 1 → ∀ c, (∃ k, a c * q c < a k * q k) →
      sInf ((fun f => ∑ k, q k * Ψ k f) '' Ω) <
        sInf ((fun f => ∑ k, q k * Ψ k f) '' {f | f ∈ Ω ∧ ∀ k, f k ≤ f c})) :
    ∀ ε > 0, ∃ δ > 0, ∀ q : Fin K → ℝ, (∀ c, 0 ≤ q c) → ∑ c, q c = 1 →
      ∀ c, (∃ k, a c * q c + ε ≤ a k * q k) → ∀ f ∈ Ω, (∀ k, f k ≤ f c) →
        sInf ((fun f => ∑ k, q k * Ψ k f) '' Ω) + δ ≤ ∑ k, q k * Ψ k f := by sorry

end FoundationsML.MultiClass
