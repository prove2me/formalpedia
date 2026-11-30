-- Prove2me | Theorems.hex_b4.hex_f9.Thm_Formalism_CL_CSharpG_dg_sub
-- name    : Formalism.CL.CSharpG.dg_sub
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T18:36:15.478151+00:00
-- url     : https://prove2.me/theorems/b4f9d926-5d6f-5047-8d22-6c6cb0b00587
-- title:
--   CSharp G: dg sub
-- statement:
--   The CSharp G construction uses the dg sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCSharpG.lean#L93-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCSharpG.lean#L93-L95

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

theorem Formalism.CL.CSharpG.dg_sub {D : ℕ} {f g : PowerSeries ℚ_[p]} (hf : Dg p D f) (hg : Dg p D g) :
    Dg p D (f - g) := by sorry
