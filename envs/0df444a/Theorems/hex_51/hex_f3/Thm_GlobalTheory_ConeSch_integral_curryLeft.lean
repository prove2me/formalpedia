-- Prove2me | Theorems.hex_51.hex_f3.Thm_GlobalTheory_ConeSch_integral_curryLeft
-- name    : GlobalTheory.ConeSch.integral_curryLeft
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:25:38.854714+00:00
-- url     : https://prove2.me/theorems/51f3a8c0-74fd-4a12-ae11-94d6b2cd0bad
-- title:
--   Cone Sch: integral curry Left
-- statement:
--   The Cone Sch construction uses the integral curry Left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSchwartzIteratedIntegral.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSchwartzIteratedIntegral.lean#L11-L14

import Mathlib
import Definitions.hex_b9.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSchwartzIteratedIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.ConeSch
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem GlobalTheory.ConeSch.integral_curryLeft {α : Type} [MeasurableSpace α] (ν : Measure α) {n : ℕ}
    (F : α → ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) => V) ℂ) :
    ∫ a, (F a).curryLeft ∂ν = (∫ a, F a ∂ν).curryLeft := by sorry
