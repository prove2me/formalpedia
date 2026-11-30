-- Prove2me | Theorems.hex_9a.hex_b7.Thm_Formalism_CL_CSharpG_norm_p_inv
-- name    : Formalism.CL.CSharpG.norm_p_inv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T18:38:02.563988+00:00
-- url     : https://prove2.me/theorems/9ab71c21-f392-4594-aa35-b7d1e269ae2b
-- title:
--   CSharp G: norm p inv
-- statement:
--   The CSharp G construction uses the norm p inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCSharpG.lean#L127-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCSharpG.lean#L127-L128

import Definitions.hex_04.hex_a8.Def_Formalism_WachModuleLifts_Statement
import Definitions.hex_ae.hex_c9.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset PowerSeries
noncomputable section
open Formalism Formalism.CL
open Formalism.CL.CSharpG
variable {p : ℕ} [hp : Fact p.Prime]

theorem Formalism.CL.CSharpG.norm_p_inv : ‖(p : ℚ_[p])⁻¹‖ = (p : ℝ) := by sorry
