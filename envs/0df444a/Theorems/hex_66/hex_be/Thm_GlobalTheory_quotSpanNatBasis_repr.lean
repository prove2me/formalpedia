-- Prove2me | Theorems.hex_66.hex_be.Thm_GlobalTheory_quotSpanNatBasis_repr
-- name    : GlobalTheory.quotSpanNatBasis_repr
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:34:58.645865+00:00
-- url     : https://prove2.me/theorems/66be60e7-94f0-4e02-bed9-90bc76abaddc
-- title:
--   Global Theory: quot Span Nat Basis repr
-- statement:
--   The Global Theory construction uses the quot Span Nat Basis repr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntCastTraceEqTraceQuotientOfMem.lean#L56-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntCastTraceEqTraceQuotientOfMem.lean#L56-L62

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

theorem GlobalTheory.quotSpanNatBasis_repr {S : Type} [CommRing S] {ι : Type} [Fintype ι]
    (b : Module.Basis ι ℤ S) (n : ℕ) [NeZero n] [Algebra (ZMod n) (S ⧸ Ideal.span {((n : ℕ) : S)})]
    (s : S) (i : ι) : (quotSpanNatBasis b n).repr (Ideal.Quotient.mk (Ideal.span {((n : ℕ) : S)}) s) i =
      ((b.repr s i : ℤ) : ZMod n) := by sorry
