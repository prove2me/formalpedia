-- Prove2me | Theorems.hex_c9.hex_ad.Thm_GlobalTheory_TorsionForm_ReframeHor_differentiableAt_per
-- name    : GlobalTheory.TorsionForm.ReframeHor.differentiableAt_per
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T13:11:25.958517+00:00
-- url     : https://prove2.me/theorems/c9ad5a1b-4bd9-4041-973f-c96aa97c4cf7
-- title:
--   Reframe Hor: differentiable At per
-- statement:
--   The Reframe Hor construction uses the differentiable At per property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FderivReframeHorizontal.lean#L50-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FderivReframeHorizontal.lean#L50-L56

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_68.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodVectorMoebiusTransform
import Definitions.hex_04.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapSymplecticTransform
import Definitions.hex_cb.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FderivReframeHorizontal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.ReframeHor
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}

theorem GlobalTheory.TorsionForm.ReframeHor.differentiableAt_per (σ : E → Matrix (Fin g) (Fin g) ℂ) {b₀ : E}
    (hσ : ∀ i j, DifferentiableAt ℂ (fun b => σ b i j) b₀) (x : Fl g) :
    DifferentiableAt ℂ (fun b => per (σ b) x) b₀ := by sorry
