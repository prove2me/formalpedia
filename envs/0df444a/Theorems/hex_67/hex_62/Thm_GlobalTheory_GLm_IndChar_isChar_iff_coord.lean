-- Prove2me | Theorems.hex_67.hex_62.Thm_GlobalTheory_GLm_IndChar_isChar_iff_coord
-- name    : GlobalTheory.GLm.IndChar.isChar_iff_coord
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T20:48:08.284411+00:00
-- url     : https://prove2.me/theorems/6762c49f-0ed5-570c-8c97-08935e89b6a4
-- title:
--   Ind Char: is Char iff coord
-- statement:
--   The Ind Char construction uses the is Char iff coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsCharIffCoord.lean#L11-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsCharIffCoord.lean#L11-L23

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_20.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_IsCharacterOverSubfieldInducedClassFunction
import Definitions.hex_19.hex_32.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_IsCharacterOverSubfieldOfRepresentation
import Definitions.hex_a3.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsCharIffCoord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.IndChar

theorem GlobalTheory.GLm.IndChar.isChar_iff_coord {G : Type} [Group G] (χ : G → ℂ) :
    GlobalTheory.GLq.IsChar χ ↔ GlobalTheory.BI.IsChar ℂ ℂ χ := by sorry
