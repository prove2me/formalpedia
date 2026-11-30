-- Prove2me | Theorems.hex_7c.hex_d9.Thm_Formalism_CL_CSharp_coeff_Zp_pow_self
-- name    : Formalism.CL.CSharp.coeff_Zp_pow_self
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T18:52:20.101597+00:00
-- url     : https://prove2.me/theorems/7cd91bf3-6f3f-45b2-a7cd-3aa04d7e6502
-- title:
--   CSharp: coeff Zp pow self
-- statement:
--   The CSharp construction uses the coeff Zp pow self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCSharp.lean#L62-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCSharp.lean#L62-L67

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

theorem Formalism.CL.CSharp.coeff_Zp_pow_self (r : ℕ) : (Zp p ^ r).coeff (p * r) = (p : ℚ_[p])⁻¹ ^ r := by sorry
