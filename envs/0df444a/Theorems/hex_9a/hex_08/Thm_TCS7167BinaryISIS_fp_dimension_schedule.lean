-- Prove2me | Theorems.hex_9a.hex_08.Thm_TCS7167BinaryISIS_fp_dimension_schedule
-- name    : TCS7167BinaryISIS.fp_dimension_schedule
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T20:49:02.562761+00:00
-- url     : https://prove2.me/theorems/9a08f785-4a36-5f7b-9f10-3e184adf7198
-- title:
--   The binary-ISIS dimension schedule is polynomial-time computable
-- statement:
--   Every dimension of the binary-ISIS challenge schedule is computable in polynomial time from the input length, written in unary: the level $j = \mathrm{level}(N)$, the number of rows $2^j$, the number of columns $8j2^j$, the residue width $4j$, and the budget.
--
--   The level is defined as the largest $j \le N$ whose budget fits in $N$, so computing it needs a bounded search with a comparison at every step — the one ingredient a write-only output stream denies a machine directly. Two things make it available. First, a comparison whose answer is a length, obtained from truncated subtraction, so no branch is needed. Second, bounded iteration, which runs the search $N$ times.
--
--   The loop carries only $N$, the capped powers $2^j$ and $j2^j$, and a running count. Capping every carried quantity at $N+1$ is what keeps the state polynomial: the true values grow exponentially in $j$, but a capped value satisfies the same recurrence, and a capped value decides the comparison the same way, because any quantity that reaches the cap already exceeds the budget. Since the budget is monotone in $j$, the largest $j$ that fits is also the *count* of levels that fit, which is what the loop accumulates. The remaining dimensions follow by re-running the same loop for $j$ passes, where the caps no longer bind because $j2^j$ is at most the budget, hence at most $N$.
-- source:
--   Derived statement, proved here in the Atlas multi-tape model of Atlas500/GroupB/Models.lean, whose output stream is write-only, over the binary-ISIS schedule of TCS7167_BinaryISIS; cf. M. Ajtai, Generating hard instances of lattice problems, STOC 1996, for the parameter schedule.

import Definitions.hex_84.hex_c3.Def_TCS7167_BinaryISIS
open Atlas500.B TCS7167BinaryISIS

theorem TCS7167BinaryISIS.fp_dimension_schedule :
    FP (fun w : Word => unary (level w.length)) ∧
    FP (fun w : Word => unary (rows (level w.length))) ∧
    FP (fun w : Word => unary (cols (level w.length))) ∧
    FP (fun w : Word => unary (ebits (level w.length))) ∧
    FP (fun w : Word => unary (budget (level w.length))) := by
  sorry
