-- Prove2me | Theorems.hex_8d.hex_e6.Thm_Formalism_CL_CSharpG_E_bd
-- name    : Formalism.CL.CSharpG.E_bd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T18:37:12.643139+00:00
-- url     : https://prove2.me/theorems/8de6cfb0-920a-40f9-8f94-108e7885073a
-- title:
--   CSharp G: E bd
-- statement:
--   The CSharp G construction uses the E bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCSharpG.lean#L305-L309
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCSharpG.lean#L305-L309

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

theorem Formalism.CL.CSharpG.E_bd (g n : ℕ) :
    Bd p (1 / (p:ℝ) ^ g) (n * -((p - 1 : ℕ) : ℝ)) (hh p g ^ n - TT p g ^ n) := by sorry
