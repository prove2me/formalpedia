-- Prove2me | Theorems.hex_50.hex_53.Thm_GlobalTheory_abs_log_mul_rpow_le_of_near
-- name    : GlobalTheory.abs_log_mul_rpow_le_of_near
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:12:52.391134+00:00
-- url     : https://prove2.me/theorems/5053699d-0032-4726-9571-baf0137b6be9
-- title:
--   Global Theory: abs log mul rpow le of near
-- statement:
--   The Global Theory construction uses the abs log mul rpow le of near property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicParameterIntegral.lean#L6-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicParameterIntegral.lean#L6-L28

import Mathlib
import Definitions.hex_69.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicParameterIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory

theorem GlobalTheory.abs_log_mul_rpow_le_of_near {x t σ δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) (ht : |t - σ| < δ) :
    |Real.log x| * x ^ t ≤ (x ^ (σ - 2 * δ) + x ^ (σ + 2 * δ)) / δ := by sorry
