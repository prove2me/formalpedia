-- Prove2me | Theorems.hex_53.hex_c2.Thm_GlobalTheory_ReframeVert_differentiableAt_den_apply
-- name    : GlobalTheory.ReframeVert.differentiableAt_den_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:04:34.728005+00:00
-- url     : https://prove2.me/theorems/53c2f0e1-fb66-4967-99b2-46452f3cbf65
-- title:
--   Reframe Vert: differentiable At den apply
-- statement:
--   The Reframe Vert construction uses the differentiable At den apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReframeVerticalDerivative.lean#L27-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReframeVerticalDerivative.lean#L27-L33

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_50.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapMoebiusDenomUnit
import Definitions.hex_35.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvEntryDifferentiableAt
import Definitions.hex_5d.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReframeVerticalDerivative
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
open GlobalTheory GlobalTheory.ReframeVert

theorem GlobalTheory.ReframeVert.differentiableAt_den_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
    (B : Set E) (τ : E → Matrix (Fin g) (Fin g) ℂ) (γ : Sp g) (hτ : IsPeriodMap B τ) {b : E}
    (hb : b ∈ B) (i j : Fin g) : DifferentiableAt ℂ (fun y => den γ (τ y) i j) b := by sorry
