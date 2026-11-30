-- Prove2me | Theorems.hex_62.hex_25.Thm_GlobalTheory_BasicFlow_main
-- name    : GlobalTheory.BasicFlow.main
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T00:30:21.187809+00:00
-- url     : https://prove2.me/theorems/62257106-fb4b-4a66-bbb0-4b83f4703ef2
-- title:
--   Basic Flow: main
-- statement:
--   The Basic Flow construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/DropLevelsBasic.lean#L243-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/DropLevelsBasic.lean#L243-L243

import Mathlib
import Definitions.hex_58.hex_f4.Def_Formalism_DropLevelBounds_Statement
import Definitions.hex_00.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_DropLevelsBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.UnitaryBoundIntegral Formalism.IncomingBounds
open GlobalTheory GlobalTheory.BasicFlow

theorem GlobalTheory.BasicFlow.main : DropLevelsBasic ∧ SplitLarge := by sorry
