-- Prove2me | Theorems.hex_58.hex_42.Thm_GlobalTheory_flatcoord_im_vecMul
-- name    : GlobalTheory.flatcoord_im_vecMul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:26:50.902053+00:00
-- url     : https://prove2.me/theorems/5842f1d6-b699-445d-963b-ce48915b5e95
-- title:
--   Global Theory: flatcoord im vec Mul
-- statement:
--   The Global Theory construction uses the flatcoord im vec Mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodTorusFlatCoordsInverse.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodTorusFlatCoordsInverse.lean#L12-L14

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_4a.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodTorusFlatCoordsInverse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
open GlobalTheory

theorem GlobalTheory.flatcoord_im_vecMul {g : ℕ} (p : Fin g → ℝ) (τ : Matrix (Fin g) (Fin g) ℂ) (i : Fin g) :
    (((fun k => (p k : ℂ)) ᵥ* τ) i).im = (p ᵥ* τ.map Complex.im) i := by sorry
