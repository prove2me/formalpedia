-- Prove2me | Theorems.hex_96.hex_62.Thm_P2M_GapCVP_ThreeCNFReduction_accumulatorVariable_ne_paddingVariable__c4a2f88478e9
-- name    : P2M_GapCVP_ThreeCNFReduction_accumulatorVariable_ne_paddingVariable__c4a2f88478e9
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:55:15.527216+00:00
-- url     : https://prove2.me/theorems/9662ce31-1510-4c6b-a192-b26994eee6cc
-- title:
--   P2M_GapCVP_ThreeCNFReduction_accumulatorVariable_ne_paddingVariable__c4a2f88478e9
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

theorem P2M_GapCVP_ThreeCNFReduction_accumulatorVariable_ne_paddingVariable__c4a2f88478e9
    (clauseIndex prefixIndex : ℕ) :
    accumulatorVariable clauseIndex prefixIndex ≠ paddingVariable₁ := by sorry

alias «GapCVP».«ThreeCNFReduction».«accumulatorVariable_ne_paddingVariable₁» := P2M_GapCVP_ThreeCNFReduction_accumulatorVariable_ne_paddingVariable__c4a2f88478e9
