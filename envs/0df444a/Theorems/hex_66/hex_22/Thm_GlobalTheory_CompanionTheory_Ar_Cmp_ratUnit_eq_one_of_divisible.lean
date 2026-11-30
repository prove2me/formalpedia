-- Prove2me | Theorems.hex_66.hex_22.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_ratUnit_eq_one_of_divisible
-- name    : GlobalTheory.CompanionTheory.Ar.Cmp.ratUnit_eq_one_of_divisible
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:40:37.661339+00:00
-- url     : https://prove2.me/theorems/6622ca32-fca9-4db4-a4c1-8e7261964f57
-- title:
--   Cmp: rat Unit eq one of divisible
-- statement:
--   The Cmp construction uses the rat Unit eq one of divisible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/EqOneOfPowEqLeExponent.lean#L14-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/EqOneOfPowEqLeExponent.lean#L14-L33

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

theorem GlobalTheory.CompanionTheory.Ar.Cmp.ratUnit_eq_one_of_divisible :
    ∀ x : ℚˣ, (∀ n : ℕ, 0 < n → ∃ y : ℚˣ, y ^ n = x) → x = 1 := by sorry
