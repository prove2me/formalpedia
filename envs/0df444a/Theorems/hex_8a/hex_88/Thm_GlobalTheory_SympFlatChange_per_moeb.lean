-- Prove2me | Theorems.hex_8a.hex_88.Thm_GlobalTheory_SympFlatChange_per_moeb
-- name    : GlobalTheory.SympFlatChange.per_moeb
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:18:43.051939+00:00
-- url     : https://prove2.me/theorems/8a88ee8b-ed1c-5f0d-8999-5bca23f32b9c
-- title:
--   Symp Flat Change: per moeb
-- statement:
--   The Symp Flat Change construction uses the per moeb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatCoordsSymplecticPullbackForm.lean#L68-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatCoordsSymplecticPullbackForm.lean#L68-L77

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

theorem GlobalTheory.SympFlatChange.per_moeb {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (γ : Sp g) (hY : IsUnit (den γ τ))
    (x : Fl g) : per (moeb γ τ) (x ᵥ* (γ⁻¹).mat) = per τ x ᵥ* (den γ τ)⁻¹ := by sorry
