-- Prove2me | Theorems.hex_4f.hex_47.Thm_GlobalTheory_TorsionForm_ReframeHor_im_vecMul_ofReal
-- name    : GlobalTheory.TorsionForm.ReframeHor.im_vecMul_ofReal
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T13:11:00.167339+00:00
-- url     : https://prove2.me/theorems/4f472d94-e8e0-5a80-a69d-a4b0a61c0653
-- title:
--   Reframe Hor: im vec Mul of Real
-- statement:
--   The Reframe Hor construction uses the im vec Mul of Real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FderivReframeHorizontal.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FderivReframeHorizontal.lean#L21-L23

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

theorem GlobalTheory.TorsionForm.ReframeHor.im_vecMul_ofReal (p : Fin g → ℝ) (T : Matrix (Fin g) (Fin g) ℂ) (j : Fin g) :
    (((fun i => (p i : ℂ)) ᵥ* T) j).im = (p ᵥ* T.map Complex.im) j := by sorry
