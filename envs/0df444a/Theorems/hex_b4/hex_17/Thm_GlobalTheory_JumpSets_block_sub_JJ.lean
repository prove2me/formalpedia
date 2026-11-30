-- Prove2me | Theorems.hex_b4.hex_17.Thm_GlobalTheory_JumpSets_block_sub_JJ
-- name    : GlobalTheory.JumpSets.block_sub_JJ
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:13:58.557063+00:00
-- url     : https://prove2.me/theorems/b417b58e-5bec-5595-bc18-a3f82db91657
-- title:
--   Jump Sets: block sub JJ
-- statement:
--   The Jump Sets construction uses the block sub JJ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/JumpSetDistinctOfRealPlaceFacts.lean#L287-L292
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/JumpSetDistinctOfRealPlaceFacts.lean#L287-L292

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

theorem GlobalTheory.JumpSets.block_sub_JJ (up : Bool) (j : ℕ) (ρ : D.what₂.Tau) (q : ℚ) (hq : q ∈ blockJ D) : q ∈ JJ D up j ρ := by sorry
