-- Prove2me | Theorems.hex_c3.hex_c5.Thm_GlobalTheory_CharDec_class_eq_zero_of_orth
-- name    : GlobalTheory.CharDec.class_eq_zero_of_orth
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:42:31.003146+00:00
-- url     : https://prove2.me/theorems/c3c57375-3f90-5d35-b576-fd9f5fd1f3e2
-- title:
--   Char Dec: class eq zero of orth
-- statement:
--   The Char Dec construction uses the class eq zero of orth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CharacterDecompositionAndClassFunctionExpansion.lean#L82-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CharacterDecompositionAndClassFunctionExpansion.lean#L82-L162

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_e5.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralIdempotentOfIrrCharacterOrthogonalCentralStatement
import Definitions.hex_b4.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteIrrCharactersAndFinsumCentralIdempotentsEqStatement
import Definitions.hex_f5.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharacterDecompositionAndClassFunctionExpansion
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
open GlobalTheory GlobalTheory.CharDec

theorem GlobalTheory.CharDec.class_eq_zero_of_orth {G : Type} [Group G] [Fintype G] (f : G → ℂ) (hf : IsClass f)
    (h0 : ∀ ρ : G → ℂ, IsIrr ρ → ip f ρ = 0) : f = 0 := by sorry
