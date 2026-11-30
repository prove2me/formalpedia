-- Prove2me | Theorems.hex_a1.hex_c5.Thm_GlobalTheory_ConeSch_hasFDerivAt_integral_curry
-- name    : GlobalTheory.ConeSch.hasFDerivAt_integral_curry
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:25:32.735799+00:00
-- url     : https://prove2.me/theorems/a1c5cccb-ce92-449c-85ab-746c1fdc036f
-- title:
--   Cone Sch: has FDeriv At integral curry
-- statement:
--   The Cone Sch construction uses the has FDeriv At integral curry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSchwartzIteratedIntegral.lean#L16-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSchwartzIteratedIntegral.lean#L16-L30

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

theorem GlobalTheory.ConeSch.hasFDerivAt_integral_curry {α : Type} [MeasurableSpace α] (ν : Measure α) {n : ℕ}
    (F : α → V → ContinuousMultilinearMap ℝ (fun _ : Fin n => V) ℂ)
    (F' : α → V → ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) => V) ℂ) (c : α → ℝ)
    (hF : ∀ a v, HasFDerivAt (F a) (F' a v).curryLeft v)
    (hFm : ∀ v, AEStronglyMeasurable (fun a => F a v) ν) (hFi : ∀ v, Integrable (fun a => F a v) ν)
    (hF'm : ∀ v, AEStronglyMeasurable (fun a => F' a v) ν) (hb : ∀ a v, ‖F' a v‖ ≤ c a)
    (hc : Integrable c ν) (v : V) :
    HasFDerivAt (fun w => ∫ a, F a w ∂ν) (∫ a, F' a v ∂ν).curryLeft v := by sorry
