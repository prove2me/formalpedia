-- Prove2me | Theorems.hex_bd.hex_80.Thm_GlobalTheory_CompanionTheory_QuadFin_not_sq_eq_of_prime
-- name    : GlobalTheory.CompanionTheory.QuadFin.not_sq_eq_of_prime
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:20:09.462367+00:00
-- url     : https://prove2.me/theorems/bd801eae-1346-4646-b2ba-964ab922e4f8
-- title:
--   Quad Fin: not sq eq of prime
-- statement:
--   The Quad Fin construction uses the not sq eq of prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FinitePrimesSumSquaresZero.lean#L28-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FinitePrimesSumSquaresZero.lean#L28-L41

import Mathlib
import Definitions.hex_32.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsHorizontalTwist
import Definitions.hex_b1.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIntegralClosureOfEssFiniteTypeField
import Definitions.hex_c3.hex_24.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FinitePrimesSumSquaresZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QuadFin

theorem GlobalTheory.CompanionTheory.QuadFin.not_sq_eq_of_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (b : ℚ)
    (h : (p : ℚ) = q * b ^ 2) : False := by sorry
