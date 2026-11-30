-- Prove2me | Theorems.hex_ab.hex_1a.Thm_GlobalTheory_TorsionForm_FrameContr_frame_scalar
-- name    : GlobalTheory.TorsionForm.FrameContr.frame_scalar
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T21:31:16.269568+00:00
-- url     : https://prove2.me/theorems/ab1a8d2b-db94-5b5c-aac4-552e0732f376
-- title:
--   Frame Contr: frame scalar
-- statement:
--   The Frame Contr construction uses the frame scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameMapContraction.lean#L116-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameMapContraction.lean#L116-L139

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_1c.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapComp
import Definitions.hex_bd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameMapContraction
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
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FrameContr

theorem GlobalTheory.TorsionForm.FrameContr.frame_scalar {g : ℕ} (n : ℕ) (D : Matrix (Fin g) (Fin g) ℂ) (hD : IsUnit D) (d : Fin g)
    (i : Fin (n + n + g)) :
    ∑ a, star (D d a) * fibMat n (D⁻¹)ᴴ i (dzb n a) = if dzb n d = i then 1 else 0 := by sorry
