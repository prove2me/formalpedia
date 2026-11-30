-- Prove2me | Theorems.hex_c3.hex_b2.Thm_V7_Stage6StrictDeterministic_traceDisplacementBound_cons
-- name    : V7.Stage6StrictDeterministic.traceDisplacementBound_cons
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:14:35.041661+00:00
-- url     : https://prove2.me/theorems/c3b21e1d-6c6f-5aae-b042-3330bd4f786b
-- title:
--   Stage6 Strict Deterministic: trace Displacement Bound cons
-- statement:
--   The Stage6 Strict Deterministic construction uses the trace Displacement Bound cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage6StrictDeterministic/HSelection.lean#L13-L16
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage6StrictDeterministic/HSelection.lean#L13-L16

import Definitions.hex_08.hex_4c.Def_V7_Proofs_Stage6StrictDeterministic_AffineTrace
import Definitions.hex_e4.hex_70.Def_V7_Proofs_Stage6StrictDeterministic_HSelection
set_option autoImplicit true
open V7 V7.Stage6StrictDeterministic

theorem V7.Stage6StrictDeterministic.traceDisplacementBound_cons (x0 : StrictPoint)
    (obs : StrictObservation) (trace : StrictTranscript) :
    traceDisplacementBound x0 (obs :: trace) =
      max (obs.point 0 - x0 0) (traceDisplacementBound x0 trace) := by sorry

attribute [defeq] V7.Stage6StrictDeterministic.traceDisplacementBound_cons
