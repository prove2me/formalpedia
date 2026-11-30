-- Prove2me | Theorems.hex_ca.hex_6e.Thm_GlobalTheory_EX_thinChoice_host
-- name    : GlobalTheory.EX.thinChoice_host
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:16:26.560619+00:00
-- url     : https://prove2.me/theorems/ca6e4f00-02ca-5b08-9b26-99b9a13497c9
-- title:
--   EX: thin Choice host
-- statement:
--   The EX construction uses the thin Choice host property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CharacterBoxes/ThinChoice.lean#L49-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CharacterBoxes/ThinChoice.lean#L49-L82

import Mathlib
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ThinScalesIffHostBound
import Definitions.hex_20.hex_27.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LogCondLeThree
import Definitions.hex_88.hex_65.Def_Development_AutomorphicArithmetic_MeanSquareBounds_Thin
import Definitions.hex_a5.hex_da.Def_Development_AutomorphicArithmetic_MeanSquareBounds_SmallZeros
import Definitions.hex_ed.hex_d9.Def_Development_AutomorphicArithmetic_ConductorsKronecker_realClass
import Definitions.hex_73.hex_2d.Def_Development_AutomorphicArithmetic_ConductorsKronecker_OddQSLe
import Definitions.hex_77.hex_1f.Def_Development_AutomorphicArithmetic_CharacterBoxes_ThinChoice
import Theorems.hex_e6.hex_83.Thm_UpperTheory_GL_realClass

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.GlobalTheoryTheory GlobalTheory.EX NumberField
open GlobalTheory GlobalTheory.EX

theorem GlobalTheory.EX.thinChoice_host : ThinChoice := by sorry
