-- Prove2me | Theorems.hex_63.hex_02.Thm_Formalism_CL_CSharp_core
-- name    : Formalism.CL.CSharp.core
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:27:04.942498+00:00
-- url     : https://prove2.me/theorems/63020a98-a907-5a8e-8be4-7d2fea83b0c2
-- title:
--   CSharp: core
-- statement:
--   The CSharp construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCSharp.lean#L85-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCSharp.lean#L85-L113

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

theorem Formalism.CL.CSharp.core (r : ℕ) (s : Finset ℕ) (hr : r ∈ s) (a : ℕ → ℚ_[p]) (ha : ∀ n, ‖a n‖ ≤ 1)
    (v : ℕ) (hv : v < p - 1) (har : ‖a r‖ = (p : ℝ) ^ (-(v : ℤ))) :
    ‖∑ n ∈ s, (Zp p ^ n).coeff (p * r) * a n‖ = (p : ℝ) ^ ((r : ℤ) - v) := by sorry
