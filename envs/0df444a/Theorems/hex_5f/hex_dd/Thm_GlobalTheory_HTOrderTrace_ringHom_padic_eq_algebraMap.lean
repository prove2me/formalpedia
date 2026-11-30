-- Prove2me | Theorems.hex_5f.hex_dd.Thm_GlobalTheory_HTOrderTrace_ringHom_padic_eq_algebraMap
-- name    : GlobalTheory.HTOrderTrace.ringHom_padic_eq_algebraMap
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T22:37:56.99211+00:00
-- url     : https://prove2.me/theorems/5fddf294-e510-5536-a66d-39e737960612
-- title:
--   HTOrder Trace: ring Hom padic eq algebra Map
-- statement:
--   The HTOrder Trace construction uses the ring Hom padic eq algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorOrderTraceFormNondegenerate.lean#L43-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorOrderTraceFormNondegenerate.lean#L43-L70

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

theorem GlobalTheory.HTOrderTrace.ringHom_padic_eq_algebraMap : ∀ (p : ℕ) [Fact p.Prime] (B : Type) [Ring B] [Algebra ℤ_[p] B] [Module.Free ℤ_[p] B]
    (f : ℤ_[p] →+* B), f = algebraMap ℤ_[p] B := by sorry
