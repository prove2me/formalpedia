-- Prove2me | Theorems.hex_69.hex_19.Thm_V7_Stage6StrictDeterministic_displacement_le_traceDisplacementBound
-- name    : V7.Stage6StrictDeterministic.displacement_le_traceDisplacementBound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:31:06.183626+00:00
-- url     : https://prove2.me/theorems/69194c97-fb72-4f75-8e52-7c028014448e
-- title:
--   Stage6 Strict Deterministic: displacement le trace Displacement Bound
-- statement:
--   The Stage6 Strict Deterministic construction uses the displacement le trace Displacement Bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage6StrictDeterministic/HSelection.lean#L25-L34
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage6StrictDeterministic/HSelection.lean#L25-L34

import Definitions.hex_08.hex_4c.Def_V7_Proofs_Stage6StrictDeterministic_AffineTrace
import Definitions.hex_e4.hex_70.Def_V7_Proofs_Stage6StrictDeterministic_HSelection
set_option autoImplicit true
open V7 V7.Stage6StrictDeterministic

theorem V7.Stage6StrictDeterministic.displacement_le_traceDisplacementBound (x0 : StrictPoint)
    {trace : StrictTranscript} {obs : StrictObservation} (hobs : obs ∈ trace) :
    obs.point 0 - x0 0 ≤ traceDisplacementBound x0 trace := by sorry
