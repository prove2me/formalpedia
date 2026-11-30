-- Prove2me | Theorems.hex_9e.hex_a6.Thm_GlobalTheory_T_krull_dim_quotient_minimal_prime_over_l
-- name    : GlobalTheory.T.krull_dim_quotient_minimal_prime_over_l
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:30:44.126872+00:00
-- url     : https://prove2.me/theorems/9ea65acc-4023-4f7b-9e71-5661e3033c3a
-- title:
--   T: krull dim quotient minimal prime over l
-- statement:
--   The T construction uses the krull dim quotient minimal prime over l property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KrullDimQuotientMinimalPrimeOverLStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KrullDimQuotientMinimalPrimeOverLStatement.lean#L7-L8

import Mathlib
import Definitions.hex_56.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KrullDimQuotientMinimalPrimeOverL
import Mathlib
import Definitions.hex_82.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RingKrullDimQuotientEqOfMemMinimalPrimes
import Definitions.hex_07.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpanFinrankMaximalIdealLeNcardOfLeSupSq
import Definitions.hex_ca.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KrullDimQuotientMinimalPrimeOverLStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.krull_dim_quotient_minimal_prime_over_l : ∀ (A : Type) [CommRing A] [IsDomain A] [CharZero A] [Algebra.FiniteType ℤ A] (l : ℕ) [Fact l.Prime] (q : Ideal A) [q.IsPrime], q ∈ (Ideal.span {(l : A)}).minimalPrimes → ∀ d : ℕ, Algebra.trdeg ℤ A = d → ringKrullDim (A ⧸ q) = d := by sorry
