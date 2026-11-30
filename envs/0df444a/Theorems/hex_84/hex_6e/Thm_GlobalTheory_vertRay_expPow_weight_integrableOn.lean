-- Prove2me | Theorems.hex_84.hex_6e.Thm_GlobalTheory_vertRay_expPow_weight_integrableOn
-- name    : GlobalTheory.vertRay_expPow_weight_integrableOn
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:43:16.701884+00:00
-- url     : https://prove2.me/theorems/846ebb4b-0414-4925-97f4-c53876431bdf
-- title:
--   Global Theory: vert Ray exp Pow weight integrable On
-- statement:
--   The Global Theory construction uses the vert Ray exp Pow weight integrable On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntegrableOnVerticalRayNormIntegralLe.lean#L6-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntegrableOnVerticalRayNormIntegralLe.lean#L6-L33

import Mathlib
import Definitions.hex_cf.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegrableOnVerticalRayNormIntegralLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Set
open GlobalTheory

theorem GlobalTheory.vertRay_expPow_weight_integrableOn (c : ℝ) (m : ℕ) (hc : 0 < c) :
    IntegrableOn (fun s : ℝ => Real.exp (-c * s) * (1 + s) ^ m) (Ioi 0) := by sorry
