-- Prove2me | Theorems.hex_6d.hex_2f.Thm_GlobalTheory_FlatTypeOneOne_herm_im
-- name    : GlobalTheory.FlatTypeOneOne.herm_im
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:37:07.219915+00:00
-- url     : https://prove2.me/theorems/6d2f7955-81d5-41dd-92bd-46b775d0ce3b
-- title:
--   Flat Type One One: herm im
-- statement:
--   The Flat Type One One construction uses the herm im property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatFormTypeOneOne.lean#L13-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatFormTypeOneOne.lean#L13-L20

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_21.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormTypeOneOne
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
open GlobalTheory GlobalTheory.FlatTypeOneOne

theorem GlobalTheory.FlatTypeOneOne.herm_im {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (v w : Fin g → ℂ) :
    (herm τ v w).im = ((fun i => (v i).im) ᵥ* (τ.map Complex.im)⁻¹) ⬝ᵥ (fun i => (w i).re) -
      ((fun i => (v i).re) ᵥ* (τ.map Complex.im)⁻¹) ⬝ᵥ (fun i => (w i).im) := by sorry
