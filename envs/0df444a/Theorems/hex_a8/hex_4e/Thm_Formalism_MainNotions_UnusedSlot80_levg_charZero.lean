-- Prove2me | Theorems.hex_a8.hex_4e.Thm_Formalism_MainNotions_UnusedSlot80_levg_charZero
-- name    : Formalism.MainNotions.UnusedSlot80.levg_charZero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:54:15.391277+00:00
-- url     : https://prove2.me/theorems/a84e587c-e4e8-524c-8b1e-861bb6da2091
-- title:
--   Unused Slot80: levg char Zero
-- statement:
--   The Unused Slot80 construction uses the levg char Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/AnnihilatorLevelsUnramifiedStatement.lean#L563-L566
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/AnnihilatorLevelsUnramifiedStatement.lean#L563-L566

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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.UnusedSlot80.KL

theorem Formalism.MainNotions.UnusedSlot80.levg_charZero {l : ℕ} [Fact l.Prime] (LL : FinExt l) : CharZero ↥(OL LL) := by sorry
