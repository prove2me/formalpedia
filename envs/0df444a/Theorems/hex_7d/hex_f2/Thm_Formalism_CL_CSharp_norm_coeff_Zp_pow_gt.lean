-- Prove2me | Theorems.hex_7d.hex_f2.Thm_Formalism_CL_CSharp_norm_coeff_Zp_pow_gt
-- name    : Formalism.CL.CSharp.norm_coeff_Zp_pow_gt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T18:52:39.563953+00:00
-- url     : https://prove2.me/theorems/7df24068-5a51-4639-b7e3-03fb086e10a1
-- title:
--   CSharp: norm coeff Zp pow gt
-- statement:
--   The CSharp construction uses the norm coeff Zp pow gt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCSharp.lean#L69-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCSharp.lean#L69-L83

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

theorem Formalism.CL.CSharp.norm_coeff_Zp_pow_gt (r n : ℕ) (hn : r < n) :
    ‖(Zp p ^ n).coeff (p * r)‖ ≤ (p : ℝ) ^ ((r : ℤ) - ((p - 1 : ℕ) : ℤ)) := by sorry
