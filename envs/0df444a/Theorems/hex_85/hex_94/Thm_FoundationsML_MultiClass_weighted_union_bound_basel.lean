-- Prove2me | Theorems.hex_85.hex_94.Thm_FoundationsML_MultiClass_weighted_union_bound_basel
-- name    : FoundationsML.MultiClass.weighted_union_bound_basel
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:55:12.931152+00:00
-- url     : https://prove2.me/theorems/8594171b-6936-55e6-a6ff-b9b6000e55e5
-- title:
--   Union over cost functions: $\sum_{k\ge1}e^{-2(t+\sqrt{\log k})^2}\le\frac{\pi^2}{6}e^{-2t^2}\le2e^{-2t^2}$ (Koltchinskii–Panchenko, Eq. (2.5))
-- statement:
--   This is the union-bound step (2.5) in the proof of Theorem 1 of Koltchinskii and Panchenko, where a margin bound valid for a single cost function $\varphi$ is made uniform over a countable family $\varphi_1,\varphi_2,\dots$.
--
--   Let $\mu$ be a measure and $E_1,E_2,\dots$ events, and let $t\ge0$. Suppose that for every $k\ge1$
--
--   $$
--   \mu(E_k)\le\exp\Big(-2\big(t+\sqrt{\log k}\big)^2\Big).
--   $$
--
--   Then
--
--   $$
--   \mu\Big(\bigcup_{k\ge1}E_k\Big)\ \le\ \frac{\pi^2}{6}\,e^{-2t^2}\ \le\ 2e^{-2t^2}.
--   $$
--
--   In the paper, $E_k$ is the event that the generalization error exceeds $P_n\varphi_k(f)+4L(\varphi_k)R_n(\mathcal F)+(t+\sqrt{\log k})/\sqrt n$ for some $f$. Each such event has probability at most $\exp(-2(t+\sqrt{\log k})^2)$ by the bounded-difference inequality, so the price of uniformity over $k$ is only the additive term $\sqrt{\log k/n}$.
--
--   **Formalization Note** The events are indexed by $k\in\mathbb N$ starting at $0$, so that $E_k$ here corresponds to the paper's index $k+1$, with the bound $\exp(-2(t+\sqrt{\log(k+1)})^2)$.
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1) (2002); arXiv:math/0405343, https://arxiv.org/abs/math/0405343, Section 2, proof of Theorem 1, Eq. (2.5), p. 6

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory Real in
theorem weighted_union_bound_basel {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (E : ℕ → Set Ω) (t : ℝ)
    (ht : 0 ≤ t)
    (hE : ∀ k : ℕ, μ (E k) ≤
      ENNReal.ofReal (Real.exp (-2 * (t + Real.sqrt (Real.log ((k : ℝ) + 1))) ^ 2))) :
    μ (⋃ k, E k) ≤ ENNReal.ofReal (π ^ 2 / 6 * Real.exp (-2 * t ^ 2)) ∧
      π ^ 2 / 6 * Real.exp (-2 * t ^ 2) ≤ 2 * Real.exp (-2 * t ^ 2) := by sorry

end FoundationsML.MultiClass
