-- Prove2me | Theorems.hex_5b.hex_c6.Thm_GlobalTheory_JumpSets_jb_cloud
-- name    : GlobalTheory.JumpSets.jb_cloud
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T05:40:41.734439+00:00
-- url     : https://prove2.me/theorems/5bc63b06-bc89-41b7-aae2-01c8ea60c7f9
-- title:
--   Jump Sets: jb cloud
-- statement:
--   The Jump Sets construction uses the jb cloud property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/JumpSetDistinctOfRealPlaceFacts.lean#L408-L416
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/JumpSetDistinctOfRealPlaceFacts.lean#L408-L416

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

theorem GlobalTheory.JumpSets.jb_cloud (F : JFacts L j ρ) {q : ℚ} (hq : q ∈ cloudJ D j ρ) :
    sz D j ρ ≤ q - c0 D ∧ ((q - c0 D : ℚ) : ℝ) ≤ ((sz D j ρ : ℚ) : ℝ) + L.Sc := by sorry
