-- Prove2me | Theorems.hex_51.hex_69.Thm_Formalism_MainNotions_DIV_HookProducts_RBCompl3_log_M_le
-- name    : Formalism.MainNotions.DIV.HookProducts.RBCompl3.log_M_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:16:13.418929+00:00
-- url     : https://prove2.me/theorems/5169dee3-8082-5b57-8e08-fd8730af37f1
-- title:
--   RBCompl3: log M le
-- statement:
--   The RBCompl3 construction uses the log M le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/HookProducts/Compl3Record.lean#L203-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/HookProducts/Compl3Record.lean#L203-L215

import Definitions.hex_17.hex_4d.Def_Formalism_SharpRestriction_Divisibility_HookProducts_AbsPhFSubLeOfLe
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_eb.hex_e3.Def_Formalism_SharpRestriction_Divisibility_HookProducts_Compl3Record
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.HookProducts Formalism.MainNotions.DIV.HookProducts.RBCompl3
open Formalism.BasicNotions

theorem Formalism.MainNotions.DIV.HookProducts.RBCompl3.log_M_le (L : Scale) : Real.log (6 * L.x ^ 6 * L.b) ≤ 5 + 6 * (L.L / L.eps) + L.L := by sorry
