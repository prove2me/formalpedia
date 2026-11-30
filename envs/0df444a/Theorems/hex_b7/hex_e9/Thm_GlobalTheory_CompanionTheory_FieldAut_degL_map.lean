-- Prove2me | Theorems.hex_b7.hex_e9.Thm_GlobalTheory_CompanionTheory_FieldAut_degL_map
-- name    : GlobalTheory.CompanionTheory.FieldAut.degL_map
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T21:26:57.591971+00:00
-- url     : https://prove2.me/theorems/b7e909f4-2478-51c0-9054-dcb3ee3221b2
-- title:
--   Field Aut: deg L map
-- statement:
--   The Field Aut construction uses the deg L map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ComplexFieldAutActsHarishChandraCharacters.lean#L66-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ComplexFieldAutActsHarishChandraCharacters.lean#L66-L68

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_e7.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ComplexFieldAutActsHarishChandraCharacters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FieldAut
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.CompanionTheory.FieldAut.degL_map (σ : ℂ ≃+* ℂ) (L : List (Pc g)) :
    degL (L.map fun p => (⟨p.1, σ ∘ p.2⟩ : Pc g)) = degL L := by sorry
