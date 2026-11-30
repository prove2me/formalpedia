-- Prove2me | Theorems.hex_5b.hex_a4.Thm_Formalism_CL_CSharpG_bd_sub
-- name    : Formalism.CL.CSharpG.bd_sub
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T18:35:06.463073+00:00
-- url     : https://prove2.me/theorems/5ba4195b-134c-557e-b14c-9341dda2ae19
-- title:
--   CSharp G: bd sub
-- statement:
--   The CSharp G construction uses the bd sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCSharpG.lean#L60-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCSharpG.lean#L60-L62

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

theorem Formalism.CL.CSharpG.bd_sub {α c : ℝ} {f g : PowerSeries ℚ_[p]} (hf : Bd p α c f) (hg : Bd p α c g) :
    Bd p α c (f - g) := by sorry
