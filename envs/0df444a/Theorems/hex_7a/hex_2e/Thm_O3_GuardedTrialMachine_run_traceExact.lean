-- Prove2me | Theorems.hex_7a.hex_2e.Thm_O3_GuardedTrialMachine_run_traceExact
-- name    : O3.GuardedTrialMachine.run_traceExact
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:32:39.179521+00:00
-- url     : https://prove2.me/theorems/7a2ec35e-7bd9-4957-8a3b-c9698c38b543
-- title:
--   Guarded Trial Machine: run trace Exact
-- statement:
--   The Guarded Trial Machine construction uses the run trace Exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Oracle.lean#L177-L182
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Oracle.lean#L177-L182

import Definitions.hex_4e.hex_a8.Def_O3_Foundation
import Definitions.hex_e0.hex_87.Def_O3_Oracle
set_option autoImplicit true
open O3

theorem O3.GuardedTrialMachine.run_traceExact {d : ℕ}
    (machine : GuardedTrialMachine d) (oracle : PairOracle d)
    {M D : ℝ} {fuel : ℕ} {report : TrialReport d}
    (hrun : machine.run oracle M D fuel = some report) :
    TraceExact oracle report.observations := by sorry
