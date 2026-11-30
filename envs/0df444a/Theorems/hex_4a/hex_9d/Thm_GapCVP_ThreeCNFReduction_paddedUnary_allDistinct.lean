-- Prove2me | Theorems.hex_4a.hex_9d.Thm_GapCVP_ThreeCNFReduction_paddedUnary_allDistinct
-- name    : GapCVP.ThreeCNFReduction.paddedUnary_allDistinct
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:55:15.527216+00:00
-- url     : https://prove2.me/theorems/4a9d36e1-fb49-4af9-a837-a3051892a5c8
-- title:
--   GapCVP.ThreeCNFReduction.paddedUnary_allDistinct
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

theorem GapCVP.ThreeCNFReduction.paddedUnary_allDistinct (a : Literal)
    (ha₀ : a.1 ≠ paddingVariable₀)
    (ha₁ : a.1 ≠ paddingVariable₁) :
    allDistinct (paddedUnary a) := by sorry
