-- Prove2me | Theorems.hex_50.hex_26.Thm_Formalism_CL_CSharp_norm_coeff_Zp_pow_le
-- name    : Formalism.CL.CSharp.norm_coeff_Zp_pow_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T18:52:46.235712+00:00
-- url     : https://prove2.me/theorems/502608fe-3686-4b6c-9368-0028a99aa4b4
-- title:
--   CSharp: norm coeff Zp pow le
-- statement:
--   The CSharp construction uses the norm coeff Zp pow le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCSharp.lean#L34-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCSharp.lean#L34-L51

import Definitions.hex_04.hex_a8.Def_Formalism_WachModuleLifts_Statement
import Definitions.hex_b1.hex_d1.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharp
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
open Formalism.CL.CSharp
variable {p : ℕ} [hp : Fact p.Prime]

theorem Formalism.CL.CSharp.norm_coeff_Zp_pow_le (n m : ℕ) (h : (p - 1) * n ≤ m) :
    ‖(Zp p ^ n).coeff m‖ ≤ (p : ℝ) ^ (m - (p - 1) * n) := by sorry
