-- Prove2me | Theorems.hex_54.hex_31.Thm_GlobalTheory_AbsIrrDescent_isAbsIrrChar_of_isIrr
-- name    : GlobalTheory.AbsIrrDescent.isAbsIrrChar_of_isIrr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:58:40.246598+00:00
-- url     : https://prove2.me/theorems/5431941b-5f9f-5bfe-8e35-f85e608e63aa
-- title:
--   Abs Irr Descent: is Abs Irr Char of is Irr
-- statement:
--   The Abs Irr Descent construction uses the is Abs Irr Char of is Irr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsSimpleModuleOfFinrankEnd.lean#L55-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsSimpleModuleOfFinrankEnd.lean#L55-L84

import Mathlib
import Definitions.hex_97.hex_96.Def_Formalism_LocalToGlobal_Divisibility_GoodPartHermitianSpec
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_83.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_IsCharOfIsPrimitiveRoot
import Definitions.hex_19.hex_32.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_IsCharacterOverSubfieldOfRepresentation
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSimpleModuleOfFinrankEnd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq Polynomial
open scoped Classical
open GlobalTheory GlobalTheory.AbsIrrDescent

theorem GlobalTheory.AbsIrrDescent.isAbsIrrChar_of_isIrr : ∀ (K : Type) [Field K] (σ : K →+* ℂ) (G : Type) [Group G] [Fintype G] (χ : G → K), IsIrr (fun t => σ (χ t)) → Formalism.L2.DIV.IsAbsIrrChar χ := by sorry
