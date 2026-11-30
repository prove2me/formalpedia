-- Prove2me | Theorems.hex_bc.hex_47.Thm_GlobalTheory_HTOrderTrace_inj_tmul
-- name    : GlobalTheory.HTOrderTrace.inj_tmul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T22:38:30.088048+00:00
-- url     : https://prove2.me/theorems/bc47aa52-40a6-4bc8-93f0-be385a2ec091
-- title:
--   HTOrder Trace: inj tmul
-- statement:
--   The HTOrder Trace construction uses the inj tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorOrderTraceFormNondegenerate.lean#L114-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorOrderTraceFormNondegenerate.lean#L114-L120

import Mathlib
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_db.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorOrderTraceFormNondegenerate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.HTOrderTrace

theorem GlobalTheory.HTOrderTrace.inj_tmul (p : ℕ) [Fact p.Prime] (O : Type) [Ring O] [Module.Free ℤ O] (x : O)
    (h : (1 : ℤ_[p]) ⊗ₜ[ℤ] x = 0) : x = 0 := by sorry
