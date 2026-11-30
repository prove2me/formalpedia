-- Prove2me | Theorems.hex_a2.hex_e9.Thm_GlobalTheory_JumpSets_hc_b_mono
-- name    : GlobalTheory.JumpSets.hc_b_mono
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:14:01.25204+00:00
-- url     : https://prove2.me/theorems/a2e972f4-bdbb-5ad9-940a-6deb6330b876
-- title:
--   Jump Sets: hc b mono
-- statement:
--   The Jump Sets construction uses the hc b mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/JumpSetDistinctOfRealPlaceFacts.lean#L72-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/JumpSetDistinctOfRealPlaceFacts.lean#L72-L85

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
variable {R : Ranks} (P : HCParam R)

theorem GlobalTheory.JumpSets.hc_b_mono : ∀ (i j : ℕ) (hi : i < R.m) (hj : j < R.m), i < j → P.b ⟨i, hi⟩ < P.b ⟨j, hj⟩ := by sorry
