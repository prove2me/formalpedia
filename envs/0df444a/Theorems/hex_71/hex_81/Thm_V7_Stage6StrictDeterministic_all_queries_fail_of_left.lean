-- Prove2me | Theorems.hex_71.hex_81.Thm_V7_Stage6StrictDeterministic_all_queries_fail_of_left
-- name    : V7.Stage6StrictDeterministic.all_queries_fail_of_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:45:25.025929+00:00
-- url     : https://prove2.me/theorems/718180e7-526a-4465-a169-c88511b2b21b
-- title:
--   Stage6 Strict Deterministic: all queries fail of left
-- statement:
--   The Stage6 Strict Deterministic construction uses the all queries fail of left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage6StrictDeterministic/Indistinguishability.lean#L31-L41
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage6StrictDeterministic/Indistinguishability.lean#L31-L41

import Definitions.hex_bd.hex_c4.Def_V7_Proofs_Stage6StrictDeterministic_HardInstance
import Definitions.hex_28.hex_ce.Def_V7_Proofs_Stage6StrictDeterministic_Indistinguishability
set_option autoImplicit true
open V7 V7.Stage6StrictDeterministic

theorem V7.Stage6StrictDeterministic.all_queries_fail_of_left {eps H : ℝ} (heps : 0 < eps)
    (x0 : StrictPoint) {trace : StrictTranscript} {N : ℕ}
    (hlen : trace.length = N)
    (hleft : ∀ obs ∈ trace, obs.point 0 - x0 0 < H) :
    StrictAllFirstNQueriesFail eps (hardOracle eps x0 H) trace N := by sorry
