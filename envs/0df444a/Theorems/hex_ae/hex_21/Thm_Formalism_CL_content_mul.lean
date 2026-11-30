-- Prove2me | Theorems.hex_ae.hex_21.Thm_Formalism_CL_content_mul
-- name    : Formalism.CL.content_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T19:12:01.406207+00:00
-- url     : https://prove2.me/theorems/ae219929-9231-5a05-a74d-f3bf3bb6ced5
-- title:
--   CL: content mul
-- statement:
--   The CL construction uses the content mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCLower.lean#L27-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCLower.lean#L27-L34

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

theorem Formalism.CL.content_mul (g : ℕ) (f f' : PowerSeries ℚ_[p]) (hf : Content p g f)
    (hf' : Content p g f') : Content p g (f * f') := by sorry
