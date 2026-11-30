-- Prove2me | Theorems.hex_c6.hex_d8.Thm_Formalism_CL_CSOddG_U_succ
-- name    : Formalism.CL.CSOddG.U_succ
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T18:41:46.245342+00:00
-- url     : https://prove2.me/theorems/c6d86573-f6e7-444f-81d9-ea6c7085020b
-- title:
--   CSOdd G: U succ
-- statement:
--   The CSOdd G construction uses the U succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCSharpOddG.lean#L34-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCSharpOddG.lean#L34-L49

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

theorem Formalism.CL.CSOddG.U_succ (g : ℕ) : U p (g + 1) =
    Polynomial.C ((p : ℚ_[p]) ^ (p - 1)) * U p g ^ (p - 1) * (U p g - 1) + 1 := by sorry
