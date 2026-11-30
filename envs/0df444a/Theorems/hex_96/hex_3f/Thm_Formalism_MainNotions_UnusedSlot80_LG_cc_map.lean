-- Prove2me | Theorems.hex_96.hex_3f.Thm_Formalism_MainNotions_UnusedSlot80_LG_cc_map
-- name    : Formalism.MainNotions.UnusedSlot80.LG.cc_map
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:54:22.81389+00:00
-- url     : https://prove2.me/theorems/963f8118-8ed8-5a16-a892-85d0aba7c13d
-- title:
--   LG: cc map
-- statement:
--   The LG construction uses the cc map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/AnnihilatorLevelsUnramifiedStatement.lean#L53-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/AnnihilatorLevelsUnramifiedStatement.lean#L53-L64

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

theorem Formalism.MainNotions.UnusedSlot80.LG.cc_map (τ : PowerSeries O →ₐ[O] PowerSeries O) (h0 : constantCoeff (τ X) = 0)
    (f : PowerSeries O) : constantCoeff (τ f) = constantCoeff f := by sorry
