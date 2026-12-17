-- Prove2me | Theorems.hex_9d.hex_df.Thm_ContractMechDesigner_harmonic_ratio_asymptotic
-- name    : ContractMechDesigner.harmonic_ratio_asymptotic
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T18:05:53.734151+00:00
-- url     : https://prove2.me/theorems/9ddfcc14-54a1-5cc6-8e72-d079f1763534
-- title:
--   $B_n(q) \le 1 + C\log\log n/\log n$ (asymptotics in Theorem 4.3)
-- statement:
--   Let $H_n = 1 + \frac12 + \cdots + \frac1n$ be the $n$-th harmonic number and let $q \in (0,1]$. Define
--
--   $$
--   B_n(q) = \left(1 - \frac{\ln H_n}{H_n}\right)^{-1}\left(1 - \left(1 - \frac{q}{e^{H_n - \ln H_n + 1}}\right)^{n}\right)^{-1}.
--   $$
--
--   Then there are a constant $C$ and an integer $N \ge 3$ such that for every $n \ge N$,
--
--   $$
--   B_n(q) \;\le\; 1 + C\,\frac{\log\log n}{\log n}.
--   $$
--
--   In the proof of Theorem 4.3 this is the final asymptotic step with $q = 1 - F(0)$: the upper bound $B_n(1-F(0))$ on the price of anarchy for identical MHR agents is $1 + O_n(\log\log n/\log n)$, so PoDM and PoA tend to $1$ as $n \to \infty$.
-- source:
--   Bai, Feng, Liu, Ma and Xiao, Contracting with a Mechanism Designer, arXiv:2507.12054v2, proof of Theorem 4.3, p. 48 (PDF 49), the chain of inequalities following 'Notice that ln n <= H_n <= ln n + gamma + 1/2'

import Mathlib

open Real

namespace ContractMechDesigner
theorem harmonic_ratio_asymptotic (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    ∃ C : ℝ, ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      (1 - Real.log (harmonic n : ℝ) / (harmonic n : ℝ))⁻¹ *
          (1 - (1 - q / Real.exp ((harmonic n : ℝ) - Real.log (harmonic n : ℝ) + 1)) ^ n)⁻¹ ≤
        1 + C * (Real.log (Real.log n) / Real.log n) := by sorry
end ContractMechDesigner
