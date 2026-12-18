-- Prove2me | Theorems.hex_d4.hex_91.Thm_OnlineSelfishLB_lqTop_props
-- name    : OnlineSelfishLB.lqTop_props
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T01:14:44.814084+00:00
-- url     : https://prove2.me/theorems/d491edc8-e912-54be-b6fc-7b9d325ef255
-- title:
--   Properties of the fastest-group mechanism ($q=1$)
-- statement:
--   Let $d\ge1$ be an integer. Consider the mechanism $F_m=\mathrm{lqMech}(1,d,\mathrm{true})$ on $m$ related machines. It rounds the reported speeds down to powers of $2^d$ and splits every job equally over the machines of the fastest rounded speed. It charges the Myerson fees and pays the Archer–Tardos payments.
--
--   Then there is a constant $C>0$, depending only on $d$, such that for every $m\ge1$:
--
--   1. $F_m$ is valid;
--   2. $F_m$ is machine-side truthful and job-side truthful;
--   3. for all positive speeds $s$ and sizes $p$,
--   $$\mathbb E\,\|C\|_1\le C\,m^{0}(\log_2 m+1)^{2}\,\mathrm{OPT}_1 ;$$
--   4. and $\|C\|_1\le C\,m^{0}(\log_2 m+1)^{2}\,\mathrm{OPT}_1$ with probability at least $1-1/m^2$.
--
--   These are exactly the clauses of Theorem 2 at $q=1$. The source notes that for $q=1$ the mechanism "can be viewed as scheduling all the jobs to the fastest machine" (p. 17).
-- source:
--   Wang, Xu and Zhang, Online Selfish Load Balancing, arXiv:2412.20711v3, Theorem 2 (p. 17), Lemmas 11, 13-17 and Section B.3 (pp. 23-29); mechanism: platform definition OnlineSelfishLB_LqMech (variant of Algorithm 3).

import Mathlib
import Definitions.hex_0a.hex_e0.Def_OnlineSelfishLB_LqMech

namespace OnlineSelfishLB

/-- The `q = 1` case: the mechanism `lqMech 1 d true`, which splits every job equally over the
fastest group of speeds rounded to powers of `2^d`, is valid, machine-side and job-side truthful,
and its `ℓ1` objective is within the bound of Theorem 2 at `q = 1` in expectation and with
probability at least `1 − 1/m²`. -/
theorem lqTop_props :
    ∀ d : ℕ, 1 ≤ d → ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 0 < m →
      IsValid (lqMech 1 d true m).alg ∧
        MachineTruthful (lqMech 1 d true m).alg (lqMech 1 d true m).pay ∧
        JobTruthful (lqMech 1 d true m).alg (lqMech 1 d true m).fee ∧
        ∀ (n : ℕ) (s : Fin m → ℝ) (p : Fin n → ℝ), (∀ i, 0 < s i) → (∀ j, 0 < p j) →
          expObj (lqMech 1 d true m).alg s p (fun ω => lqNorm 1 (completion s p ω)) ≤
              C * (m : ℝ) ^ ((1 / (1 : ℝ)) * (1 - 1 / 1)) *
                (Real.logb 2 m + 1) ^ (1 + 1 / (1 : ℝ) ^ 2) * optLq 1 s p ∧
            1 - 1 / (m : ℝ) ^ 2 ≤
              probEvent (lqMech 1 d true m).alg s p
                (fun ω => lqNorm 1 (completion s p ω) ≤
                  C * (m : ℝ) ^ ((1 / (1 : ℝ)) * (1 - 1 / 1)) *
                    (Real.logb 2 m + 1) ^ (1 + 1 / (1 : ℝ) ^ 2) * optLq 1 s p) := by sorry

end OnlineSelfishLB
