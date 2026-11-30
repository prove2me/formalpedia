-- Prove2me | Theorems.hex_67.hex_6d.Thm_Formalism_CL_CSOddG_pQ_ne
-- name    : Formalism.CL.CSOddG.pQ_ne
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T18:37:58.236472+00:00
-- url     : https://prove2.me/theorems/676d50f1-b671-478e-9be5-3b7ca17ed2ef
-- title:
--   CSOdd G: p Q ne
-- statement:
--   The CSOdd G construction uses the p Q ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCSharpOddG.lean#L26-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCSharpOddG.lean#L26-L26

import Definitions.hex_04.hex_a8.Def_Formalism_WachModuleLifts_Statement
import Definitions.hex_3b.hex_37.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.CL
open Formalism.CL.CSOddG
variable {p : ℕ} [hp : Fact p.Prime]

theorem Formalism.CL.CSOddG.pQ_ne : (p : ℚ_[p]) ≠ 0 := by sorry
