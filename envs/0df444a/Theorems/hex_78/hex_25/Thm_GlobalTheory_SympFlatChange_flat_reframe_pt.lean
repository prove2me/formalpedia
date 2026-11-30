-- Prove2me | Theorems.hex_78.hex_25.Thm_GlobalTheory_SympFlatChange_flat_reframe_pt
-- name    : GlobalTheory.SympFlatChange.flat_reframe_pt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:18:43.314458+00:00
-- url     : https://prove2.me/theorems/7825c99d-e1b7-5b93-bfa7-0227634c015c
-- title:
--   Symp Flat Change: flat reframe pt
-- statement:
--   The Symp Flat Change construction uses the flat reframe pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatCoordsSymplecticPullbackForm.lean#L87-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatCoordsSymplecticPullbackForm.lean#L87-L94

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

theorem GlobalTheory.SympFlatChange.flat_reframe_pt {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {τ : E → Matrix (Fin g) (Fin g) ℂ} (γ : Sp g) (P : Pt E g) (hS : IsSiegel (τ P.1))
    (hS' : IsSiegel (moeb γ (τ P.1))) (hY : IsUnit (den γ (τ P.1))) :
    flat (fun b => moeb γ (τ b)) (reframe τ γ P) = flat τ P ᵥ* (γ⁻¹).mat := by sorry
