-- Prove2me | Theorems.hex_90.hex_75.Thm_GlobalTheory_SympFlatChange_riem_vecMul_symp
-- name    : GlobalTheory.SympFlatChange.riem_vecMul_symp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:19:11.751746+00:00
-- url     : https://prove2.me/theorems/9075bf04-943f-431a-86de-56a8c3d39aa4
-- title:
--   Symp Flat Change: riem vec Mul symp
-- statement:
--   The Symp Flat Change construction uses the riem vec Mul symp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatCoordsSymplecticPullbackForm.lean#L151-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatCoordsSymplecticPullbackForm.lean#L151-L155

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_38.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapSymplecticTransformStatement
import Definitions.hex_f3.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatCoordsSymplecticPullbackForm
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
noncomputable section
open GlobalTheory GlobalTheory.SympFlatChange

theorem GlobalTheory.SympFlatChange.riem_vecMul_symp {g : ℕ} (γ : Sp g) (x y : Fl g) :
    riem (x ᵥ* γ.mat) (y ᵥ* γ.mat) = riem x y := by sorry
