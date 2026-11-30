-- Prove2me | Theorems.hex_be.hex_d9.Thm_FoundationsML_MultiClass_empirical_gamma_bound_monotone_in_gamma
-- name    : FoundationsML.MultiClass.empirical_gamma_bound_monotone_in_gamma
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:14:41.848217+00:00
-- url     : https://prove2.me/theorems/bed9f778-e783-522d-a78a-c56ece4cee7a
-- title:
--   The empirical $\gamma$-bound $\big(n^{1-\gamma/2}\hat\delta_n(\gamma;f)^\gamma\big)^{-1}$ is nondecreasing in $\gamma\in(0,1]$ (Koltchinskii–Panchenko)
-- statement:
--   In Section 3 of their paper, Koltchinskii and Panchenko define the empirical $\gamma$-margin of a function $f$ by
--   $$
--   \hat\delta_n(\gamma;f)=\sup\Big\{\delta\in(0,1):\ \delta^{\gamma}P_n\{f\le\delta\}\le n^{-1+\gamma/2}\Big\},\qquad\gamma\in(0,1].
--   $$
--   Their margin bounds then take the form $P\{f\le0\}\le C\big(n^{1-\gamma/2}\hat\delta_n(\gamma;f)^{\gamma}\big)^{-1}$. They remark that this *$\gamma$-bound* increases in $\gamma$. Hence the bounds with $\gamma<1$ are tighter than the bounds of their Section 2, which correspond to $\gamma=1$.
--
--   We prove the remark for an arbitrary nondecreasing function in place of the empirical distribution function $\delta\mapsto P_n\{f\le\delta\}$. Let $n\ge1$ be an integer and let $p:\mathbb R\to\mathbb R$ be nondecreasing with $p\le1$. For $\gamma\in(0,1]$ put
--   $$
--   \hat\delta(\gamma)=\sup\Big\{\delta\in(0,1):\ \delta^{\gamma}p(\delta)\le n^{-1+\gamma/2}\Big\}.
--   $$
--   Then:
--
--   1. $0<\hat\delta(\gamma)\le1$ for every $\gamma\in(0,1]$;
--   2. the function
--   $$
--   \gamma\ \longmapsto\ \frac{1}{n^{1-\gamma/2}\,\hat\delta(\gamma)^{\gamma}}
--   $$
--   is nondecreasing on $(0,1]$.
--
--   **Formalization Note** Powers are real powers (`Real.rpow`), and the supremum is `sSup` of the defining set. Its first part shows that the set is nonempty, so the supremum is not the junk value of `sSup ∅`.
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1) (2002); arXiv:math/0405343, https://arxiv.org/abs/math/0405343, Section 3, p. 11, paragraph before Theorem 5: with hat delta_n(gamma; f) := sup{delta in (0,1) : delta^gamma P_n{f <= delta} <= n^{-1+gamma/2}}, 'the quantity (n^{1-gamma/2} hat delta_n(gamma; f)^gamma)^{-1} (the gamma-bound) increases in gamma in (0,1]'

import Mathlib

namespace FoundationsML.MultiClass

theorem empirical_gamma_bound_monotone_in_gamma (n : ℕ) (hn : 1 ≤ n) (p : ℝ → ℝ) (hp : Monotone p) (hp1 : ∀ δ, p δ ≤ 1) :
    (∀ γ ∈ Set.Ioc (0 : ℝ) 1,
      0 < sSup {δ ∈ Set.Ioo (0 : ℝ) 1 | δ ^ γ * p δ ≤ (n : ℝ) ^ (-1 + γ / 2)} ∧
      sSup {δ ∈ Set.Ioo (0 : ℝ) 1 | δ ^ γ * p δ ≤ (n : ℝ) ^ (-1 + γ / 2)} ≤ 1) ∧
    MonotoneOn (fun γ : ℝ => 1 / ((n : ℝ) ^ (1 - γ / 2) *
      (sSup {δ ∈ Set.Ioo (0 : ℝ) 1 | δ ^ γ * p δ ≤ (n : ℝ) ^ (-1 + γ / 2)}) ^ γ))
      (Set.Ioc 0 1) := by sorry

end FoundationsML.MultiClass
