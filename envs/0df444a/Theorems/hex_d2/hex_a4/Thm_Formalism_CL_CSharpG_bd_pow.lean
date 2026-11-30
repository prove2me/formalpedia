-- Prove2me | Theorems.hex_d2.hex_a4.Thm_Formalism_CL_CSharpG_bd_pow
-- name    : Formalism.CL.CSharpG.bd_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T18:34:58.620053+00:00
-- url     : https://prove2.me/theorems/d2a4d784-3aa5-5649-a441-14d6e0b69d06
-- title:
--   CSharp G: bd pow
-- statement:
--   The CSharp G construction uses the bd pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCSharpG.lean#L43-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCSharpG.lean#L43-L50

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

theorem Formalism.CL.CSharpG.bd_pow {α c : ℝ} (hα : 0 ≤ α) {f : PowerSeries ℚ_[p]} (hf : Bd p α c f) :
    ∀ n : ℕ, Bd p α (n * c) (f ^ n)
  := by sorry
