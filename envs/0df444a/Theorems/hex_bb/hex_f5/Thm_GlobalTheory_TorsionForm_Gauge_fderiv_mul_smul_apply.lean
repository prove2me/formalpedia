-- Prove2me | Theorems.hex_bb.hex_f5.Thm_GlobalTheory_TorsionForm_Gauge_fderiv_mul_smul_apply
-- name    : GlobalTheory.TorsionForm.Gauge.fderiv_mul_smul_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:53:44.596153+00:00
-- url     : https://prove2.me/theorems/bbf5a4ed-16c4-49dd-b962-6a3a74ebbb5e
-- title:
--   Gauge: fderiv mul smul apply
-- statement:
--   The Gauge construction uses the fderiv mul smul apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnectionSmul.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnectionSmul.lean#L14-L17

import Mathlib
import Definitions.hex_b3.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnFormSmul
import Definitions.hex_0e.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}

theorem GlobalTheory.TorsionForm.Gauge.fderiv_mul_smul_apply {ρ : Pt E g → ℂ} {s : Pt E g → Ext (n + n + g)} {P : Pt E g}
    (hρ : DifferentiableAt ℝ ρ P) (hs : DifferentiableAt ℝ s P) (v : Pt E g) :
    fderiv ℝ (fun Q => ρ Q • s Q) P v = ρ P • fderiv ℝ s P v + fderiv ℝ ρ P v • s P := by sorry
