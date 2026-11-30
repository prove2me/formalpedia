-- Prove2me | Theorems.hex_5e.hex_ce.Thm_GlobalTheory_intCast_trace_eq_trace_quotient_of_mem
-- name    : GlobalTheory.intCast_trace_eq_trace_quotient_of_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:28:30.343807+00:00
-- url     : https://prove2.me/theorems/5ece07ea-34e7-4318-a6e7-00fdf3b0021e
-- title:
--   Global Theory: int Cast trace eq trace quotient of mem
-- statement:
--   The Global Theory construction uses the int Cast trace eq trace quotient of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntCastTraceEqTraceQuotientOfMem.lean#L96-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntCastTraceEqTraceQuotientOfMem.lean#L96-L140

import Mathlib
import Definitions.hex_82.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntCastTraceEqTraceQuotientOfMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory

theorem GlobalTheory.intCast_trace_eq_trace_quotient_of_mem (L : Type) [Field L] [NumberField L] (l b : ℕ) [Fact l.Prime]
    (I Q : Ideal (𝓞 L)) (hsup : I ⊔ Q = ⊤) (hmul : I * Q = Ideal.span {((l ^ b : ℕ) : 𝓞 L)})
    [Algebra (ZMod (l ^ b)) (𝓞 L ⧸ I)] (x : 𝓞 L) (hx : x ∈ Q) :
    ((Algebra.trace ℤ (𝓞 L) x : ℤ) : ZMod (l ^ b)) =
      Algebra.trace (ZMod (l ^ b)) (𝓞 L ⧸ I) (Ideal.Quotient.mk I x) := by sorry
