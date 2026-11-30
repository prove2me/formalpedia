-- Prove2me | Theorems.hex_79.hex_6c.Thm_HouseAllocLT_LowerBound_deficiency_mean_bound
-- name    : HouseAllocLT.LowerBound.deficiency_mean_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:57:32.509255+00:00
-- url     : https://prove2.me/theorems/796c65a1-09e7-52ba-92a8-95a2c07b2216
-- title:
--   Expected matching deficiency is at most $\sqrt{n\ln(n+1)/2}$
-- statement:
--   Let $n\ge1$ and let $\ell_1,\dots,\ell_n$ be chosen independently and uniformly from $[n]=\{1,\dots,n\}$. For $0\le h\le n$ put $Z_h=|\{i:\ell_i\le h\}|$ and define the deficiency
--
--   $$\Delta_n=\max_{0\le h\le n}(Z_h-h).$$
--
--   Then
--
--   $$\mathbb E[\Delta_n]\le\sqrt{\frac{n\ln(n+1)}{2}}.$$
--
--   In the common-prefix construction of the lower bound, $\Delta_n$ is the number of agents that every matching must leave unmatched, so this bound controls the expected benchmark from below.
--
--   **Formalization Note** Lengths are encoded by `ℓ : Fin n → Fin n` with paper length `ℓ i + 1`; the expectation is the exact average over all $n^n$ length vectors (`profileAverage`), and `deficiency` uses truncated natural subtraction, which does not change the maximum because $h=0$ contributes $0$.
-- source:
--   Zhang, Zhao, Xu, Xi, Zhao, Optimal Truthful Approximation for House Allocation and Rank-Maximal Matchings with Ties, STOC 2027 submission #174, Lemma 3.3, first inequality of (5), PDF p.8 (printed p.6); proof in Appendix A.1, PDF p.15 (printed p.13); https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/174.pdf

import Definitions.hex_00.hex_94.Def_HouseAllocLT_LowerBound_prefixList

open scoped BigOperators

namespace HouseAllocLT.LowerBound

/-- Lemma 3.3, first inequality of (5), PDF p.8 (printed p.6), proved in Appendix A.1, PDF p.15:
for independent uniform lengths, the expected deficiency is at most √(n ln(n+1)/2). -/
theorem deficiency_mean_bound {n : ℕ} (hn : 1 ≤ n) :
    profileAverage (fun ℓ : Fin n → Fin n => (deficiency ℓ : ℝ)) ≤ deviationBound n := by sorry

end HouseAllocLT.LowerBound
