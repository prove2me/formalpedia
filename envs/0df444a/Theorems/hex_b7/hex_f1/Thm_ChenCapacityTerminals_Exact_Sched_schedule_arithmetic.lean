-- Prove2me | Theorems.hex_b7.hex_f1.Thm_ChenCapacityTerminals_Exact_Sched_schedule_arithmetic
-- name    : ChenCapacityTerminals.Exact.Sched.schedule_arithmetic
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:30:53.86545+00:00
-- url     : https://prove2.me/theorems/b7f15d4d-6961-41d2-965a-fe3ae24385eb
-- title:
--   Section 4 schedule: a good dyadic guess, $g\ge d/3$, and transition cost $\le 4Md$
-- statement:
--   These are three arithmetic facts used in the schedule of Section 4 and in the proof of Theorem 1.1.
--
--   Let $\lambda\ge 1$ be the (integral) minimum rooted cut value, and let $T\ge\lambda$ be the total positive capacity. Let $d\ge 2$, $n\ge 1$ and $M\ge 0$, and write $g=\max\{1,\lfloor d/2\rfloor\}$ for the next separator parameter.
--
--   1. **A good guess.** Among the guesses $L=2^0,2^1,\dots,2^{\lfloor\log_2T\rfloor}$ there is one with
--   $$L\le\lambda<2L .$$
--   2. **Halving loses at most a factor 3.** We have
--   $$g\ge d/3 .$$
--   3. **Cost of a transition.** The size charged by Theorem 3.2 to a transition $d\to g$ satisfies
--   $$M+\frac Mn\,d^2\cdot\frac ng\le 4Md .$$
--
--   Part 2 is the remark "using $g\ge d/3$ when $d\ge 2$", and part 3 is the bound $\widetilde O\bigl(M+\frac Mn d^2\frac ng\bigr)=\widetilde O(Md)$ for a transition. Summed over the halving schedule, it gives Eq. (6).
--
--   **Formalization Note.** The guesses are indexed by $i\le\lfloor\log_2 T\rfloor$ (`Nat.log 2 T`), and $\lfloor d/2\rfloor$ is natural-number division.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4, 'The schedule' ('One guess has L ≤ λ < 2L') and proof of Theorem 1.1 ('Theorem 3.2 bounds the total size charged to a transition d → g by Õ(M + (M/n) d² n/g) = Õ(M d), using g ≥ d/3 when d ≥ 2').

import Mathlib.Data.Nat.Log
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.Sched

theorem schedule_arithmetic (lam T d n : ℕ) (M : ℝ) (hlam : 1 ≤ lam) (hT : lam ≤ T) (hd : 2 ≤ d) (hn : 1 ≤ n)
    (hM : 0 ≤ M) :
    (∃ i : ℕ, 2 ^ i ≤ lam ∧ lam < 2 ^ (i + 1) ∧ i ≤ Nat.log 2 T) ∧
    (d : ℝ) / 3 ≤ (max 1 (d / 2) : ℕ) ∧
    M + M / n * (d : ℝ) ^ 2 * ((n : ℝ) / (max 1 (d / 2) : ℕ)) ≤ 4 * M * d := by sorry

end ChenCapacityTerminals.Exact.Sched
