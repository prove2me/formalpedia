-- Prove2me | Theorems.hex_86.hex_a0.Thm_GapCVP_CL_traceOfAssignment_eq_of_selected
-- name    : GapCVP.CL.traceOfAssignment_eq_of_selected
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:55:15.527216+00:00
-- url     : https://prove2.me/theorems/86a052de-bb5a-4c80-adde-b86a11321546
-- title:
--   GapCVP.CL.traceOfAssignment_eq_of_selected
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | GapCVP | external Lean 4.33.1 validation; bundle SHA256 48b1efd821d2a3e34fadc0f98ff0604b418a7647736e5b368a2e5f6364a2fcb0

import Mathlib
import Definitions.hex_d0.hex_ab.Def_GapCVP
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open StateTransition (EvalsToInTime)
open GapCVP
open GapCVP.TraceGolf (oneStep rebound)
open GapCVP.CL

theorem GapCVP.CL.traceOfAssignment_eq_of_selected {T S : ℕ}
    (spec : Specification T S)
    (assignment : Variable T S → Bool)
    (hsat : satisfiesFormula assignment (tableauFormula spec))
    (t : Time T) (i : Position T) (s : Symbol S)
    (hs : assignment (t, i, s) = true) :
    traceOfAssignment spec assignment hsat t i = s := by sorry
