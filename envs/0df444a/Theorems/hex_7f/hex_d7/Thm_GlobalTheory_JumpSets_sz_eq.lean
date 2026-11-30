-- Prove2me | Theorems.hex_7f.hex_d7.Thm_GlobalTheory_JumpSets_sz_eq
-- name    : GlobalTheory.JumpSets.sz_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:26:44.267198+00:00
-- url     : https://prove2.me/theorems/7fd72f5e-ce93-4a3d-ab8a-f75fb48a76bf
-- title:
--   Jump Sets: sz eq
-- statement:
--   The Jump Sets construction uses the sz eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/JumpSetDistinctOfRealPlaceFacts.lean#L107-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/JumpSetDistinctOfRealPlaceFacts.lean#L107-L108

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

theorem GlobalTheory.JumpSets.sz_eq (j : ℕ) (ρ : D.what₂.Tau) (h : j - 1 < D.R.m) : sz D j ρ = (D.hc ρ).e ⟨j - 1, h⟩ := by sorry
