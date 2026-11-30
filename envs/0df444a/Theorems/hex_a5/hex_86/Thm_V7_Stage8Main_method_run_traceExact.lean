-- Prove2me | Theorems.hex_a5.hex_86.Thm_V7_Stage8Main_method_run_traceExact
-- name    : V7.Stage8Main.method_run_traceExact
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:01:06.191091+00:00
-- url     : https://prove2.me/theorems/a58602de-20d9-581d-9c8d-1f211c107ea7
-- title:
--   Stage8 Main: method run trace Exact
-- statement:
--   The Stage8 Main construction uses the method run trace Exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage8Main/MainExecution.lean#L49-L54
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage8Main/MainExecution.lean#L49-L54

import Definitions.hex_3a.hex_55.Def_V7_Proofs_Stage8Main_Accounting
import Definitions.hex_d3.hex_c8.Def_V7_Proofs_Stage8Main_MainExecution
set_option autoImplicit true
open V7 V7.Stage8Main

theorem V7.Stage8Main.method_run_traceExact (method : O3.FirstOrderMethod d)
    (oracle : PairOracle d) (input : O3.MethodInput d) {fuel : ℕ}
    {result : O3.RunResult d}
    (hrun : method.run oracle input fuel = some result) :
    TraceExact oracle result.queries := by sorry
