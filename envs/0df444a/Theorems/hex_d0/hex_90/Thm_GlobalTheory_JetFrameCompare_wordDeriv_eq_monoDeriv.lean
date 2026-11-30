-- Prove2me | Theorems.hex_d0.hex_90.Thm_GlobalTheory_JetFrameCompare_wordDeriv_eq_monoDeriv
-- name    : GlobalTheory.JetFrameCompare.wordDeriv_eq_monoDeriv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:47:44.698309+00:00
-- url     : https://prove2.me/theorems/d09023fd-e993-57e9-a511-81446bc829a1
-- title:
--   Jet Frame Compare: word Deriv eq mono Deriv
-- statement:
--   The Jet Frame Compare construction uses the word Deriv eq mono Deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentiableOfUnitCoord.lean#L61-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentiableOfUnitCoord.lean#L61-L65

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TaylorCoefficientForms
import Definitions.hex_d3.hex_1c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TensorCoordinateForms
import Definitions.hex_0c.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSumTaylorCoordinateSpaceEntire
import Definitions.hex_6f.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOfUnitCoord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open scoped ComplexConjugate Real
noncomputable section
open GlobalTheory GlobalTheory.JetFrameCompare
open GlobalTheory.IndefiniteRowSideFullHecke Formalism.DimensionVariation
variable {E κ W : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

theorem GlobalTheory.JetFrameCompare.wordDeriv_eq_monoDeriv [Fintype κ] [DecidableEq κ] {w : (κ → ℕ) → List κ}
    (hw : TensorCoordinateForms.IsSpelling w) (v : κ → E) {F : E → ℂ} (hF : Differentiable ℂ F) (e : κ → ℕ) :
    TensorCoordinateForms.wordDeriv v (w e) F = TaylorCoefficientForms.monoDeriv v e F := by sorry
