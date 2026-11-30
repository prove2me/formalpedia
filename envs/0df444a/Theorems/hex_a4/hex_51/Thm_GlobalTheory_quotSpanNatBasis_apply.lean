-- Prove2me | Theorems.hex_a4.hex_51.Thm_GlobalTheory_quotSpanNatBasis_apply
-- name    : GlobalTheory.quotSpanNatBasis_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:36:23.966905+00:00
-- url     : https://prove2.me/theorems/a451a219-3305-4126-8748-51dbf9c9e5ed
-- title:
--   Global Theory: quot Span Nat Basis apply
-- statement:
--   The Global Theory construction uses the quot Span Nat Basis apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntCastTraceEqTraceQuotientOfMem.lean#L51-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntCastTraceEqTraceQuotientOfMem.lean#L51-L54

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

theorem GlobalTheory.quotSpanNatBasis_apply {S : Type} [CommRing S] {ι : Type} [Fintype ι]
    (b : Module.Basis ι ℤ S) (n : ℕ) [NeZero n] [Algebra (ZMod n) (S ⧸ Ideal.span {((n : ℕ) : S)})]
    (i : ι) : quotSpanNatBasis b n i = Ideal.Quotient.mk (Ideal.span {((n : ℕ) : S)}) (b i) := by sorry
