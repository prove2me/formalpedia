-- Prove2me | Theorems.hex_9f.hex_dd.Thm_FoundationsML_MultiClass_optimal_conditional_surrogate_risk_continuous
-- name    : FoundationsML.MultiClass.optimal_conditional_surrogate_risk_continuous
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:59:07.345482+00:00
-- url     : https://prove2.me/theorems/9fdd1564-dbee-54c1-9cbe-40d4c660b429
-- title:
--   $W^*(q)=\inf_{f\in\Omega}\sum_c q_c\Psi_c(f)$ is continuous on the simplex (Zhang, Lemma 27)
-- statement:
--   This is Lemma 27 of Zhang (*Statistical analysis of some multi-category large margin classification methods*, JMLR 5, 2004, Appendix B), the first step in the proof of his Theorem 3 relating surrogate risk minimization to classification consistency.
--
--   **Setting.** Let $\Psi_1,\dots,\Psi_K:\mathbb R^K\to\mathbb R$ be per-class surrogate losses on a nonempty constraint set $\Omega\subseteq\mathbb R^K$. Assume they are bounded below: there is $B$ with $\Psi_c(f)\ge B$ for all $c$ and $f\in\Omega$. For $q$ in the probability simplex
--   $$
--   \Lambda_K=\Big\{q\in\mathbb R^K:\ q_c\ge0,\ \sum_cq_c=1\Big\},
--   $$
--   let
--   $$
--   W^\ast(q)=\inf_{f\in\Omega}\sum_{c=1}^Kq_c\Psi_c(f)
--   $$
--   be the optimal conditional surrogate risk.
--
--   **Statement.** $W^\ast$ is continuous on $\Lambda_K$.
--
--   Continuity holds up to the boundary of the simplex, where some class probabilities vanish. Zhang uses it, together with compactness of $\Lambda_K$, to show that the calibration gap is uniformly positive (Lemma 28). This is what turns the pointwise ISC condition into the distribution-free consistency statement of Theorem 3.
--
--   **Formalization Note.** The infimum is `sInf` of the image of $\Omega$, and continuity is `ContinuousOn` on $\Lambda_K$ with the sup metric on $\mathbb R^K$. Only lower boundedness of the $\Psi_c$ is assumed. Their continuity, which Zhang's ISC definition also requires, is not needed for this lemma.
-- source:
--   Zhang, Statistical Analysis of Some Multi-Category Large Margin Classification Methods, JMLR 5 (2004) 1225-1251, https://www.jmlr.org/papers/volume5/zhang04b/zhang04b.pdf, Appendix B, Lemma 27 (Psi_c bounded below), used for Lemma 28 and Theorem 3

import Mathlib

namespace FoundationsML.MultiClass

open Finset

theorem optimal_conditional_surrogate_risk_continuous {K : ℕ} (Ψ : Fin K → (Fin K → ℝ) → ℝ) (Ω : Set (Fin K → ℝ)) (hΩ : Ω.Nonempty)
    (B : ℝ) (hB : ∀ c, ∀ f ∈ Ω, B ≤ Ψ c f) :
    ContinuousOn (fun q : Fin K → ℝ => sInf ((fun f => ∑ c, q c * Ψ c f) '' Ω))
      {q | (∀ c, 0 ≤ q c) ∧ ∑ c, q c = 1} := by sorry

end FoundationsML.MultiClass
