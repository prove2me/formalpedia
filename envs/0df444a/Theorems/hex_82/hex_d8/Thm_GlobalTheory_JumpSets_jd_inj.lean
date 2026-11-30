-- Prove2me | Theorems.hex_82.hex_d8.Thm_GlobalTheory_JumpSets_jd_inj
-- name    : GlobalTheory.JumpSets.jd_inj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:48:29.923177+00:00
-- url     : https://prove2.me/theorems/82d86f7b-de91-531a-89d4-452cfeedbd9d
-- title:
--   Jump Sets: jd inj
-- statement:
--   The Jump Sets construction uses the jd inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/JumpSetDistinctOfRealPlaceFacts.lean#L701-L708
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/JumpSetDistinctOfRealPlaceFacts.lean#L701-L708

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

theorem GlobalTheory.JumpSets.jd_inj {n : ℕ} (f : Fin n → ℚ) (h : ∀ a a' : Fin n, a.1 < a'.1 → f a ≠ f a') :
    Function.Injective f := by sorry
