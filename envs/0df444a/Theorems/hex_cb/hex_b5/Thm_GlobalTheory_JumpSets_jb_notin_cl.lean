-- Prove2me | Theorems.hex_cb.hex_b5.Thm_GlobalTheory_JumpSets_jb_notin_cl
-- name    : GlobalTheory.JumpSets.jb_notin_cl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T06:01:17.131068+00:00
-- url     : https://prove2.me/theorems/cbb5df40-1b61-597e-9138-a66948e34720
-- title:
--   Jump Sets: jb notin cl
-- statement:
--   The Jump Sets construction uses the jb notin cl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/JumpSetDistinctOfRealPlaceFacts.lean#L435-L444
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/JumpSetDistinctOfRealPlaceFacts.lean#L435-L444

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
variable {L : SizeData₂ D} {j : ℕ} {ρ : D.what₂.Tau}

theorem GlobalTheory.JumpSets.jb_notin_cl (F : JFacts L j ρ) {x : ℚ} (hx : |x - c0 D| ≤ ((D.R.t : ℚ) + 1) / 2) :
    x ∉ cloudJ D j ρ ∪ lowJ D j ρ := by sorry
