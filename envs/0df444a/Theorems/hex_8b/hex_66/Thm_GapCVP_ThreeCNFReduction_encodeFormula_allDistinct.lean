-- Prove2me | Theorems.hex_8b.hex_66.Thm_GapCVP_ThreeCNFReduction_encodeFormula_allDistinct
-- name    : GapCVP.ThreeCNFReduction.encodeFormula_allDistinct
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:55:15.527216+00:00
-- url     : https://prove2.me/theorems/8b66d85a-8228-4ed5-85f7-0a8f5d3407a7
-- title:
--   GapCVP.ThreeCNFReduction.encodeFormula_allDistinct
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
open GapCVP.ThreeCNFReduction
open GapCVP.CL

theorem GapCVP.ThreeCNFReduction.encodeFormula_allDistinct {T S : ℕ} (formula : Formula T S) :
    allDistinct (encodeFormula formula) := by sorry
