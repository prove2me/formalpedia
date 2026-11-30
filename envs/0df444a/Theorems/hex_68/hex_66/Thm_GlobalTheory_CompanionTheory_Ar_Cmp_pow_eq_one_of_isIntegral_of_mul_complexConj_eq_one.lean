-- Prove2me | Theorems.hex_68.hex_66.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_pow_eq_one_of_isIntegral_of_mul_complexConj_eq_one
-- name    : GlobalTheory.CompanionTheory.Ar.Cmp.pow_eq_one_of_isIntegral_of_mul_complexConj_eq_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:40:11.43474+00:00
-- url     : https://prove2.me/theorems/6866131b-e7eb-5642-ba8c-ef40e1eca72d
-- title:
--   Cmp: pow eq one of is Integral of mul complex Conj eq one
-- statement:
--   The Cmp construction uses the pow eq one of is Integral of mul complex Conj eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/PowEqOneOfIsIntegralOfMulComplexConjEqOneAlt.lean#L8-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/PowEqOneOfIsIntegralOfMulComplexConjEqOneAlt.lean#L8-L20

import Mathlib
import Definitions.hex_42.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PowEqOneOfIsIntegralOfMulComplexConjEqOneAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Filter Topology
open scoped Pointwise ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp

theorem GlobalTheory.CompanionTheory.Ar.Cmp.pow_eq_one_of_isIntegral_of_mul_complexConj_eq_one
    (E : Type) [Field E] [NumberField E] [IsCMField E] (z : E) (hz : IsIntegral ℤ z)
    (h : z * IsCMField.complexConj E z = 1) : ∃ n : ℕ, 0 < n ∧ z ^ n = 1 := by sorry
