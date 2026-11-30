-- Prove2me | Theorems.hex_9c.hex_55.Thm_Formalism_CL_coe_phiPoly
-- name    : Formalism.CL.coe_phiPoly
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T19:12:11.955267+00:00
-- url     : https://prove2.me/theorems/9c55889f-c881-46e0-90d1-d4fb5010b3c4
-- title:
--   CL: coe phi Poly
-- statement:
--   The CL construction uses the coe phi Poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCLower.lean#L94-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCLower.lean#L94-L97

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

theorem Formalism.CL.coe_phiPoly : ((phiPoly p : Polynomial ℚ_[p]) : PowerSeries ℚ_[p]) =
    (p : ℚ_[p]) • uu p 1 := by sorry
