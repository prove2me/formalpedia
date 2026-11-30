-- Prove2me | Theorems.hex_81.hex_09.Thm_FoundationsML_MultiClass_rademacher_average_abs_le_root_mean_square
-- name    : FoundationsML.MultiClass.rademacher_average_abs_le_root_mean_square
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:17:00.581228+00:00
-- url     : https://prove2.me/theorems/8109d015-3267-414a-be13-d0466ee0856a
-- title:
--   $\mathbb E_\varepsilon|m^{-1}\sum\varepsilon_ja_j|\le m^{-1/2}\sqrt{m^{-1}\sum a_j^2}$ (Koltchinskii–Panchenko, Lemma 1 in proof of Theorem 6)
-- statement:
--   Let $m\ge1$ and let $a_1,\dots,a_m$ be real numbers (in the application $a_j=g(X_j)$ for a function $g$ evaluated at a sample). Let $\varepsilon_1,\dots,\varepsilon_m$ be independent Rademacher signs, i.e. the vector $\varepsilon$ is uniform on $\{-1,1\}^m$. Then
--
--   $$
--   \mathbb E_\varepsilon\Big|\frac1m\sum_{j=1}^m\varepsilon_j a_j\Big|\;\le\;\mathbb E_\varepsilon^{1/2}\Big(\frac1m\sum_{j=1}^m\varepsilon_j a_j\Big)^2\;=\;\frac1{\sqrt m}\Big(\frac1m\sum_{j=1}^m a_j^2\Big)^{1/2}.
--   $$
--
--   In empirical-process notation the right-hand side is $m^{-1/2}\sqrt{P_m g^2}$. This is the step in the proof of Koltchinskii and Panchenko's Lemma 1 (inside Theorem 6) that bounds $\inf_{g}\mathbb E_\varepsilon|n^{-1}\sum_j\varepsilon_jg(X_j)|$ by $n^{-1/2}\inf_g\sqrt{P_ng^2}$, and hence by $\sqrt{\varepsilon/n}$ on the induction event. It is the starting term of the chaining (Dudley-type) bound for the Rademacher process over the classes $\mathcal G_N$.
--
--   **Formalization Note** The expectation over signs is written as the average over all $\sigma\in\{\text{true},\text{false}\}^m$, with sign $+1$ for true and $-1$ for false, matching the platform's `EmpiricalRademacherComplexity_v2` convention. The statement records the outer inequality (expectation of the absolute value against the root mean square).
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1) (2002); arXiv:math/0405343, https://arxiv.org/abs/math/0405343, Section 3, proof of Theorem 6 (Lemma 1), display after (3.6): inf_g E_eps|n^{-1} sum eps_j g(X_j)| <= inf_g E_eps^{1/2}|n^{-1} sum eps_j g(X_j)|^2 <= n^{-1/2} inf_g sqrt(P_n g^2)

import Mathlib

namespace FoundationsML.MultiClass

theorem rademacher_average_abs_le_root_mean_square (m : ℕ) (hm : 0 < m) (a : Fin m → ℝ) :
    (1 / (2 : ℝ) ^ m) * ∑ σ : Fin m → Bool,
        |(1 / (m : ℝ)) * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * a i| ≤
      1 / Real.sqrt m * Real.sqrt ((1 / (m : ℝ)) * ∑ i, a i ^ 2) := by sorry

end FoundationsML.MultiClass
