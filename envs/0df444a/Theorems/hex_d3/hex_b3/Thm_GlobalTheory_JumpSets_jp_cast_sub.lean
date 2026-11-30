-- Prove2me | Theorems.hex_d3.hex_b3.Thm_GlobalTheory_JumpSets_jp_cast_sub
-- name    : GlobalTheory.JumpSets.jp_cast_sub
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:48:24.95297+00:00
-- url     : https://prove2.me/theorems/d3b3f0f3-df56-533c-83fd-ee8a5263a2f5
-- title:
--   Jump Sets: jp cast sub
-- statement:
--   The Jump Sets construction uses the jp cast sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/JumpSetDistinctOfRealPlaceFacts.lean#L198-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/JumpSetDistinctOfRealPlaceFacts.lean#L198-L201

import Mathlib
import Definitions.hex_c6.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmissibleParameterJ
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_cb.hex_61.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JumpSetDistinctOfRealPlaceFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.JumpSets
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.AdmissibleParameterJ
variable {D : D7}

theorem GlobalTheory.JumpSets.jp_cast_sub (t c : ℕ) (h : c < t) : ((t - 1 - c : ℕ) : ℚ) = (t : ℚ) - 1 - c := by sorry
