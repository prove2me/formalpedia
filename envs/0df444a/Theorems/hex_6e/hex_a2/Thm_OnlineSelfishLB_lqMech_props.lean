-- Prove2me | Theorems.hex_6e.hex_a2.Thm_OnlineSelfishLB_lqMech_props
-- name    : OnlineSelfishLB.lqMech_props
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T01:10:34.666689+00:00
-- url     : https://prove2.me/theorems/6ea2bfd6-ee88-55f3-ba56-e74d3bb4e84b
-- title:
--   Properties of the certified-guess $\ell_q$ mechanism ($q>1$)
-- statement:
--   Let $q>1$, let $\gamma=q/(q-1)$, and let $d\ge1$ be an integer. Consider the mechanism $F_m=\mathrm{lqMech}(\gamma,d,\mathrm{false})$ on $m$ related machines: the certified-guess level mechanism with weights $\bar s^{\gamma}$ and speeds rounded to powers of $2^d$, with Myerson fees and Archer–Tardos payments.
--
--   Then there is a constant $C>0$, depending only on $q$ and $d$, such that for every $m\ge1$:
--
--   1. $F_m$ is valid: every allocation is a probability vector;
--   2. $F_m$ is machine-side truthful and job-side truthful in expectation;
--   3. for every positive speed vector $s$ and every finite sequence of positive sizes $p$, under truthful reports,
--   $$\mathbb E\,\|C\|_q\le C\,m^{\frac1q(1-\frac1q)}(\log_2 m+1)^{1+\frac1{q^2}}\cdot\mathrm{OPT}_q ;$$
--   4. and, with probability at least $1-1/m^2$,
--   $$\|C\|_q\le C\,m^{\frac1q(1-\frac1q)}(\log_2 m+1)^{1+\frac1{q^2}}\cdot\mathrm{OPT}_q .$$
--
--   Here $C_i$ is the completion time of machine $i$ under the random assignment, and $\mathrm{OPT}_q$ is the least $\ell_q$ norm of the completion-time vector over all integral assignments.
--
--   These are the truthfulness and competitive-ratio parts of Theorem 2 for the mechanism of the definition `OnlineSelfishLB_LqMech`, in the case $q>1$.
-- source:
--   Wang, Xu and Zhang, Online Selfish Load Balancing, arXiv:2412.20711v3, Theorem 2 (p. 17), Lemmas 11, 13-17 and Section B.3 (pp. 23-29); mechanism: platform definition OnlineSelfishLB_LqMech (variant of Algorithm 3).

import Mathlib
import Definitions.hex_0a.hex_e0.Def_OnlineSelfishLB_LqMech

namespace OnlineSelfishLB

/-- For every `q > 1` and every rounding base `2^d`, the certified-guess `ℓq` mechanism
`lqMech (q/(q−1)) d false` is valid, machine-side and job-side truthful, and
`O(m^{(1/q)(1−1/q)} (log m)^{1+1/q²})`-competitive in expectation and with probability at least
`1 − 1/m²`. -/
theorem lqMech_props :
    ∀ q : ℝ, 1 < q → ∀ d : ℕ, 1 ≤ d → ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 0 < m →
      IsValid (lqMech (q / (q - 1)) d false m).alg ∧
        MachineTruthful (lqMech (q / (q - 1)) d false m).alg (lqMech (q / (q - 1)) d false m).pay ∧
        JobTruthful (lqMech (q / (q - 1)) d false m).alg (lqMech (q / (q - 1)) d false m).fee ∧
        ∀ (n : ℕ) (s : Fin m → ℝ) (p : Fin n → ℝ), (∀ i, 0 < s i) → (∀ j, 0 < p j) →
          expObj (lqMech (q / (q - 1)) d false m).alg s p
              (fun ω => lqNorm q (completion s p ω)) ≤
              C * (m : ℝ) ^ ((1 / q) * (1 - 1 / q)) * (Real.logb 2 m + 1) ^ (1 + 1 / q ^ 2) *
                optLq q s p ∧
            1 - 1 / (m : ℝ) ^ 2 ≤
              probEvent (lqMech (q / (q - 1)) d false m).alg s p
                (fun ω => lqNorm q (completion s p ω) ≤
                  C * (m : ℝ) ^ ((1 / q) * (1 - 1 / q)) *
                    (Real.logb 2 m + 1) ^ (1 + 1 / q ^ 2) * optLq q s p) := by sorry

end OnlineSelfishLB
