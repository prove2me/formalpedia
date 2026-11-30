-- Prove2me | Theorems.hex_62.hex_3f.Thm_O3_TrialValid_traceExact
-- name    : O3.TrialValid.traceExact
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:32:32.438799+00:00
-- url     : https://prove2.me/theorems/623fe5b4-4f7d-4e38-8578-8fb702061ac6
-- title:
--   Trial Valid: trace Exact
-- statement:
--   The Trial Valid construction uses the trace Exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Oracle.lean#L207-L209
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Oracle.lean#L207-L209

import Definitions.hex_4e.hex_a8.Def_O3_Foundation
import Definitions.hex_e0.hex_87.Def_O3_Oracle
set_option autoImplicit true
open O3

theorem O3.TrialValid.traceExact {report : TrialReport d}
    (h : TrialValid oracle gradientSize eps L R M D report) :
    TraceExact oracle report.observations := by sorry
