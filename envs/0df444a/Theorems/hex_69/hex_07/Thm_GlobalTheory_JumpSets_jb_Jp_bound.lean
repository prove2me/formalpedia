-- Prove2me | Theorems.hex_69.hex_07.Thm_GlobalTheory_JumpSets_jb_Jp_bound
-- name    : GlobalTheory.JumpSets.jb_Jp_bound
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:14:30.970241+00:00
-- url     : https://prove2.me/theorems/69072738-12fd-5339-a84a-c341eaa42bc0
-- title:
--   Jump Sets: jb Jp bound
-- statement:
--   The Jump Sets construction uses the jb Jp bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/JumpSetDistinctOfRealPlaceFacts.lean#L457-L477
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/JumpSetDistinctOfRealPlaceFacts.lean#L457-L477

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

theorem GlobalTheory.JumpSets.jb_Jp_bound (F : JFacts L j ρ) {q : ℚ} (hq : q ∈ Jp D j ρ) :
    ((|q - c0 D| : ℚ) : ℝ) ≤ L.sc.b + L.Sc + L.etaSz + 1 := by sorry
