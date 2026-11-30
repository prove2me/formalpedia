-- Prove2me | Theorems.hex_c1.hex_a3.Thm_GlobalTheory_TorsionForm_FrameSmooth_entSmooth_updateRow
-- name    : GlobalTheory.TorsionForm.FrameSmooth.entSmooth_updateRow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:34:01.057326+00:00
-- url     : https://prove2.me/theorems/c1a3ec30-2b6a-5095-9802-76782b79061c
-- title:
--   Frame Smooth: ent Smooth update Row
-- statement:
--   The Frame Smooth construction uses the ent Smooth update Row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffOnFrameAt.lean#L26-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffOnFrameAt.lean#L26-L31

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_50.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapMoebiusDenomUnit
import Definitions.hex_c5.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormSmoothOnCover
import Definitions.hex_89.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnFrameAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix Set GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FrameSmooth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {B : Set E}

theorem GlobalTheory.TorsionForm.FrameSmooth.entSmooth_updateRow {m : ℕ} {f : E → Matrix (Fin m) (Fin m) ℂ} (hf : EntSmooth f B)
    (j : Fin m) (c : Fin m → ℂ) : EntSmooth (fun b => (f b).updateRow j c) B := by sorry
