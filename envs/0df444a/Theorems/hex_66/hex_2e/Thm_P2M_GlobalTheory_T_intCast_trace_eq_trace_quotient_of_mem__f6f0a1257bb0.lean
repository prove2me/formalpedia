-- Prove2me | Theorems.hex_66.hex_2e.Thm_P2M_GlobalTheory_T_intCast_trace_eq_trace_quotient_of_mem__f6f0a1257bb0
-- name    : P2M_GlobalTheory_T_intCast_trace_eq_trace_quotient_of_mem__f6f0a1257bb0
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:55:50.824335+00:00
-- url     : https://prove2.me/theorems/662e51c5-e837-51f8-88c0-c7105bac8a02
-- title:
--   P2 M Global Theory T int Cast trace eq trace quotient of mem  f6f0a1257bb0: P2 M Global Theory T int Cast trace eq trace quotient of mem  f6f0a1257bb0
-- statement:
--   The P2 M Global Theory T int Cast trace eq trace quotient of mem  f6f0a1257bb0 construction uses the P2 M Global Theory T int Cast trace eq trace quotient of mem  f6f0a1257bb0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntCastTraceEqTraceQuotientOfMemStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntCastTraceEqTraceQuotientOfMemStatement.lean#L6-L7

import Mathlib
import Definitions.hex_82.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntCastTraceEqTraceQuotientOfMem
import Mathlib
import Definitions.hex_1f.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntCastTraceEqTraceQuotientOfMemStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_intCast_trace_eq_trace_quotient_of_mem__f6f0a1257bb0 : ∀ (L : Type) [Field L] [NumberField L] (l b : ℕ) [Fact l.Prime] (I Q : Ideal (𝓞 L)), I ⊔ Q = ⊤ → I * Q = Ideal.span {((l ^ b : ℕ) : 𝓞 L)} → ∀ [Algebra (ZMod (l ^ b)) (𝓞 L ⧸ I)] (x : 𝓞 L), x ∈ Q → ((Algebra.trace ℤ (𝓞 L) x : ℤ) : ZMod (l ^ b)) = Algebra.trace (ZMod (l ^ b)) (𝓞 L ⧸ I) (Ideal.Quotient.mk I x) := by sorry

alias «GlobalTheory».«T».«intCast_trace_eq_trace_quotient_of_mem'» := P2M_GlobalTheory_T_intCast_trace_eq_trace_quotient_of_mem__f6f0a1257bb0
