-- Prove2me | Theorems.hex_9d.hex_d0.Thm_V7_Stage8Main_run_traceExact
-- name    : V7.Stage8Main.run_traceExact
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:57:18.987324+00:00
-- url     : https://prove2.me/theorems/9dd0d654-1b49-51bc-bef5-80e634f44d33
-- title:
--   Stage8 Main: run trace Exact
-- statement:
--   The Stage8 Main construction uses the run trace Exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage8Main/MainExecution.lean#L26-L47
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage8Main/MainExecution.lean#L26-L47

import Definitions.hex_3a.hex_55.Def_V7_Proofs_Stage8Main_Accounting
import Definitions.hex_d3.hex_c8.Def_V7_Proofs_Stage8Main_MainExecution
import Theorems.hex_7a.hex_2e.Thm_O3_GuardedTrialMachine_run_traceExact

set_option autoImplicit true
open V7 V7.Stage8Main

theorem V7.Stage8Main.run_traceExact (method : O3.FirstOrderMethod d)
    (oracle : PairOracle d) {fuel : ℕ} {state : method.State}
    {history : List (Observation d)} (hhistory : TraceExact oracle history)
    {result : O3.RunResult d}
    (hrun : method.runFuel oracle fuel state history = some result) :
    TraceExact oracle result.queries := by sorry
