-- Prove2me | Theorems.hex_d0.hex_2a.Thm_FixedMachinePrec_deadline_optimum_correct_small_job_count
-- name    : FixedMachinePrec.deadline_optimum_correct_small_job_count
-- status  : Proved
-- author  : @kj
-- created : 2026-11-27T11:24:51.222546+00:00
-- url     : https://prove2.me/theorems/d02a363c-5590-5dcd-9afe-169b78712f49
-- title:
--   Exact deadline and optimization for at most $2m+8$ jobs
-- statement:
--   For any acyclic input with $m\ge3$ and at most $2m+8$ jobs, Algorithm 6 decides every deadline correctly and every returned schedule meets it. Algorithm 7 constructs a schedule attaining the minimum even among real start times. No general structural hierarchy theorem is assumed.
-- source:
--   Auxiliary result for K. Jansen, Precedence Constraint Scheduling on a Fixed Number of Machines, 1 November 2026, direct bounded-job-count case of Theorem 5.12 using the one-node construction for short padded schedules; https://arxiv.org/abs/2611.09392v1.

import Mathlib
import Definitions.hex_21.hex_5f.Def_FixedMachinePrec_Deadline

namespace FixedMachinePrec

theorem deadline_optimum_correct_small_job_count (m : ℕ) (hm : 3 ≤ m) (G : Instance) (hG : G.Acyclic) (hnShort : G.n ≤ 2*m+8) :
    (∀ T : ℕ, (deadline G m T = none ↔ ¬ DeadlineFeasible G m T) ∧
      ∀ σ, deadline G m T = some σ → σ.MeetsDeadline m T) ∧
    (∃ ρ : Schedule G m, (optimum G m).2.Realizes ρ ∧ IsOptimum ρ ∧
      ρ.cmax = ((optimum G m).1 : ℝ))  := by sorry

end FixedMachinePrec
