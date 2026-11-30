-- Prove2me | Theorems.hex_ab.hex_50.Thm_Formalism_CL_content_one
-- name    : Formalism.CL.content_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T19:12:53.177432+00:00
-- url     : https://prove2.me/theorems/ab501a80-4122-4f6b-949d-461d57a04c89
-- title:
--   CL: content one
-- statement:
--   The CL construction uses the content one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCLower.lean#L36-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCLower.lean#L36-L41

import Definitions.hex_04.hex_a8.Def_Formalism_WachModuleLifts_Statement
import Definitions.hex_12.hex_3e.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCLower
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
variable {p : ℕ} [hp : Fact p.Prime]

theorem Formalism.CL.content_one (g : ℕ) : Content p g (1 : PowerSeries ℚ_[p]) := by sorry
