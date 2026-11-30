-- Prove2me | Theorems.hex_5f.hex_23.Thm_Formalism_MainNotions_UnusedSlot80_LG_exists_trunc_add
-- name    : Formalism.MainNotions.UnusedSlot80.LG.exists_trunc_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:54:57.995061+00:00
-- url     : https://prove2.me/theorems/5f23aa4d-4f73-5e8f-9d8a-7cbccf412859
-- title:
--   LG: exists trunc add
-- statement:
--   The LG construction uses the exists trunc add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/AnnihilatorLevelsUnramifiedStatement.lean#L13-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/AnnihilatorLevelsUnramifiedStatement.lean#L13-L20

import Mathlib
import Definitions.hex_a3.hex_31.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorLevelsOfGrading
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
import Definitions.hex_d9.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorLevelsUnramifiedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.LG
open PowerSeries
variable {O : Type} [CommRing O]

theorem Formalism.MainNotions.UnusedSlot80.LG.exists_trunc_add (f : PowerSeries O) (N : ℕ) :
    ∃ g, f = (trunc N f : PowerSeries O) + X ^ N * g := by sorry
