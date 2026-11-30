-- Prove2me | Theorems.hex_69.hex_16.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_eq_one_of_pow_eq_le_exponent
-- name    : GlobalTheory.CompanionTheory.Ar.Cmp.eq_one_of_pow_eq_le_exponent
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:36:39.62466+00:00
-- url     : https://prove2.me/theorems/691653de-78cf-472a-9feb-9987f536a7cd
-- title:
--   Cmp: eq one of pow eq le exponent
-- statement:
--   The Cmp construction uses the eq one of pow eq le exponent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/EqOneOfPowEqLeExponent.lean#L8-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/EqOneOfPowEqLeExponent.lean#L8-L12

import Mathlib
import Definitions.hex_0a.hex_76.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_EqOneOfPowEqLeExponent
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

theorem GlobalTheory.CompanionTheory.Ar.Cmp.eq_one_of_pow_eq_le_exponent {a n m : ℕ} (ha : a ≠ 0) (h : a ^ n = m) (hm : m ≤ n) : a = 1 := by sorry
