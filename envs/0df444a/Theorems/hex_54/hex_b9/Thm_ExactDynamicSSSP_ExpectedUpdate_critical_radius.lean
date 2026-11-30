-- Prove2me | Theorems.hex_54.hex_b9.Thm_ExactDynamicSSSP_ExpectedUpdate_critical_radius
-- name    : ExactDynamicSSSP.ExpectedUpdate.critical_radius
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:31:09.190654+00:00
-- url     : https://prove2.me/theorems/54b92753-01d6-4144-a7e7-01e7f1258a96
-- title:
--   Finite-distance tail up to the critical window
-- statement:
--   Let $\mathcal R_s$ be the largest finite unweighted distance from the source $s$ in a digraph drawn from $\mathcal G_{n,j}$ (with $\mathcal R_s=0$ if nothing but $s$ is reachable).
--
--   **Claim.** Fix $C>0$, $a\ge0$ and $\delta>0$. There is $n_0$ such that for all $n\ge n_0$, all $s$ and all $0\le j\le\min(N,\,n+an^{2/3})$,
--
--   $$\Pr_j\big(\mathcal R_s>\delta\,n^{1/3}\log n\big)\le n^{-3}.$$
--
--   This is a weak form of the critical-window distance tail (Lemma 6.7), with an arbitrarily small constant $\delta$ in front of $n^{1/3}\log n$. Combined with first-moment ball counts it gives the total hop bound in the critical window and hence the constant expected update time of Theorem 6.3.
-- source:
--   Liang–Chen–Zhang, STOC 2027 submission #223, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/223.pdf, Lemma 6.7 (p. 11; a weaker form, with $\log n$ in place of $(\log n)^{2/3}$, sufficient for Theorem 6.3); cf. Nachmias–Peres, Ann. Probab. 36(4) 2008

import Mathlib
import Definitions.hex_8b.hex_1e.Def_ExactDynamicSSSP_ExpectedUpdate_RandomModel

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate

/-- Finite-distance tail up to the critical window: for fixed `a ≥ 0` and `δ > 0`, uniformly for
`j ≤ n + a n^{2/3}`, the largest finite unweighted distance from `s` exceeds `δ n^{1/3} log n` with
probability at most `n^{-3}` once `n` is large. -/
theorem critical_radius (C : ℝ) (hC : 0 < C) (a : ℝ) (ha : 0 ≤ a) (δ : ℝ) (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ (s : Fin n) (j : ℕ),
      (j : ℝ) ≤ n + a * (n : ℝ) ^ ((2 : ℝ) / 3) → j ≤ numPairs n →
        gnm n C j {g | δ * (n : ℝ) ^ ((1 : ℝ) / 3) * Real.log n < (maxFinDist s g : ℝ)} ≤
          ENNReal.ofReal ((n : ℝ) ^ (-3 : ℝ)) := by sorry

end ExactDynamicSSSP.ExpectedUpdate
