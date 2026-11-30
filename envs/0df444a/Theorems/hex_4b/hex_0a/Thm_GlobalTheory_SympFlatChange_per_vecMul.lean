-- Prove2me | Theorems.hex_4b.hex_0a.Thm_GlobalTheory_SympFlatChange_per_vecMul
-- name    : GlobalTheory.SympFlatChange.per_vecMul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:18:42.736444+00:00
-- url     : https://prove2.me/theorems/4b0a1144-d9d8-50bb-83cc-156f58a4fb00
-- title:
--   Symp Flat Change: per vec Mul
-- statement:
--   The Symp Flat Change construction uses the per vec Mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatCoordsSymplecticPullbackForm.lean#L58-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatCoordsSymplecticPullbackForm.lean#L58-L66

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

theorem GlobalTheory.SympFlatChange.per_vecMul {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (y : Fl g) (γ : Sp g) :
    per τ (y ᵥ* γ.mat) = pC y ᵥ* (γ.mat.toBlocks₁₁.map (fun t : ℝ => (t : ℂ)) * τ +
      γ.mat.toBlocks₁₂.map (fun t : ℝ => (t : ℂ))) + qC y ᵥ* den γ τ := by sorry
