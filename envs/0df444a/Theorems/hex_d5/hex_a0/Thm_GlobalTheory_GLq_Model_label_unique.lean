-- Prove2me | Theorems.hex_d5.hex_a0.Thm_GlobalTheory_GLq_Model_label_unique
-- name    : GlobalTheory.GLq.Model.label_unique
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T19:07:09.735089+00:00
-- url     : https://prove2.me/theorems/d5a07c71-6663-58ea-8a54-2e1d4b897471
-- title:
--   Model: label unique
-- statement:
--   The Model construction uses the label unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/MemRootsBarXSubC.lean#L357-L381
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/MemRootsBarXSubC.lean#L357-L381

import Mathlib
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_a4.hex_47.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemRootsBarXSubC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.Model
open Polynomial Formalism.CyclotomicNorms
variable (g : ℕ) [hg : Fact g.Prime]
open Formalism.MainNotions.ArithmeticCylinders
variable {g}

theorem GlobalTheory.GLq.Model.label_unique (hG : Green) (L : LabelDatum g) {d : ℕ}
    (hE : ∀ χ χ' : Gn g d → ℂ, IsCusp χ → IsCusp χ' →
      (∀ y : Gn g d, Irreducible (y : Mt g d).charpoly → χ y = χ' y) → χ = χ')
    {P P' : (ZMod g)[X]} {χ : Gn g d → ℂ} (h : IsCuspOf L P χ) (h' : IsCuspOf L P' χ) : P = P' := by sorry
