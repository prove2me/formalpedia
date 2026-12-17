-- Prove2me | Theorems.hex_bc.hex_f5.Thm_GlobalTheory_LieRead_StepLetters_letter_iff
-- name    : GlobalTheory.LieRead.StepLetters.letter_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:58:32.219532+00:00
-- url     : https://prove2.me/theorems/bcf531a7-5088-5356-9d91-89e630230de9
-- title:
--   Step Letters: letter iff
-- statement:
--   The Step Letters construction uses the letter iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieLatticeStepCoordinateVectors.lean#L22-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieLatticeStepCoordinateVectors.lean#L22-L32

import Mathlib
import Definitions.hex_c9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StepIdeal
import Definitions.hex_3a.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LetterConjugation
import Definitions.hex_89.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieLatticeStepCoordinateVectors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.LieHt GlobalTheory.LieRead
open GlobalTheory GlobalTheory.LieRead GlobalTheory.LieRead.StepLetters
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}

theorem GlobalTheory.LieRead.StepLetters.letter_iff {Dw : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Datum H} (x : Letter Dw) (τ : E →+* ℂ) (j : ℕ) (hj : j < Dw.mult τ) :
    (x.1 = τ ∧ (x.2 : ℕ) = j) ↔ x = ⟨τ, ⟨j, hj⟩⟩ := by sorry
