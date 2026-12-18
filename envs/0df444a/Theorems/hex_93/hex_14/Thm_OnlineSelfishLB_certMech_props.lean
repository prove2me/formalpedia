-- Prove2me | Theorems.hex_93.hex_14.Thm_OnlineSelfishLB_certMech_props
-- name    : OnlineSelfishLB.certMech_props
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:40:50.53881+00:00
-- url     : https://prove2.me/theorems/93140b4f-6cf8-5e08-a242-115627119320
-- title:
--   Certified-guess mechanism: truthful and $O(\log m)$-competitive
-- statement:
--   Let $\mathcal M_m$ be the certified-guess mechanism `certMech m` on $m$ related machines: level-based proportional shares with guess $\Lambda_j$ equal to the least power of two passing the certificate test, independent rounding, Myerson job fees and Archer–Tardos machine payments (definition `OnlineSelfishLB_CertMech`).
--
--   There is an absolute constant $C>0$ such that for every $m\ge 1$ the following hold.
--
--   1. $\mathcal M_m$ is valid: on positive reports every allocation is a probability vector.
--   2. $\mathcal M_m$ is machine-side truthful in expectation.
--   3. $\mathcal M_m$ is job-side truthful in expectation.
--   4. For all positive speeds $s$ and every finite sequence of positive sizes $p$, under truthful reports,
--   $$
--   \mathbb E\big[\max_i C_i\big]\le C\,(\log_2 m+1)\,\mathrm{OPT}
--   \qquad\text{and}\qquad
--   \Pr\big[\max_i C_i\le C\,(\log_2 m+1)\,\mathrm{OPT}\big]\ge 1-\frac1{m^2}.
--   $$
--
--   These are exactly the conclusions of Theorem 1 of the source other than polynomial running time, for the mechanism `certMech`, a variant of Algorithm 1 with a different guess of $\mathrm{OPT}$.
--
--   **Formalization Note.** `OPT` is `optMakespan s p`; $\log m$ is read as $\log_2 m + 1$, as in the statement of Theorem 1.
-- source:
--   Wang, Xu and Zhang, Online Selfish Load Balancing, arXiv:2412.20711v3, Theorem 1 (p. 7) and Section 4.3 (pp. 16-17), for the certified-guess variant certMech of Algorithm 1

import Mathlib
import Definitions.hex_13.hex_e9.Def_OnlineSelfishLB_CertMech

namespace OnlineSelfishLB

/-- All properties of the certified-guess mechanism `certMech` required by Theorem 1, except
polynomial time: valid, machine-side and job-side truthful, and `O(log m)`-competitive in
expectation and with probability at least `1 − 1/m²`. -/
theorem certMech_props :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 0 < m →
      IsValid (certMech m).alg ∧ MachineTruthful (certMech m).alg (certMech m).pay ∧
        JobTruthful (certMech m).alg (certMech m).fee ∧
        ∀ (n : ℕ) (s : Fin m → ℝ) (p : Fin n → ℝ), (∀ i, 0 < s i) → (∀ j, 0 < p j) →
          expObj (certMech m).alg s p (fun ω => makespan (completion s p ω)) ≤
              C * (Real.logb 2 m + 1) * optMakespan s p ∧
            1 - 1 / (m : ℝ) ^ 2 ≤
              probEvent (certMech m).alg s p (fun ω => makespan (completion s p ω) ≤
                C * (Real.logb 2 m + 1) * optMakespan s p) := by sorry

end OnlineSelfishLB
