-- Prove2me | Theorems.hex_a7.hex_c9.Thm_Formalism_CL_CSharpG_key
-- name    : Formalism.CL.CSharpG.key
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T18:35:04.630648+00:00
-- url     : https://prove2.me/theorems/a7c9525f-d58f-4215-88e5-b1b25c0e004f
-- title:
--   CSharp G: key
-- statement:
--   The CSharp G construction uses the key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCSharpG.lean#L311-L341
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCSharpG.lean#L311-L341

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

theorem Formalism.CL.CSharpG.key (g n r : ℕ) :
    ‖coeff (p ^ (g + 1) * r) (hh p g ^ n) - (if n = r then (p:ℚ_[p])⁻¹ ^ r else 0)‖ ≤
      (p:ℝ) ^ ((r:ℝ) - ((p - 1 : ℕ) : ℝ)) := by sorry
