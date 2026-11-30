-- Prove2me | Theorems.hex_67.hex_21.Thm_GlobalTheory_T_exists_eq_algebraMap_of_integral_at_height_one_primes
-- name    : GlobalTheory.T.exists_eq_algebraMap_of_integral_at_height_one_primes
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:19:11.947219+00:00
-- url     : https://prove2.me/theorems/67219fb6-2d1b-4f8a-a48f-a4d046873261
-- title:
--   T: exists eq algebra Map of integral at height one primes
-- statement:
--   The T construction uses the exists eq algebra Map of integral at height one primes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEqAlgebraMapOfIntegralAtHeightOnePrimesStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEqAlgebraMapOfIntegralAtHeightOnePrimesStatement.lean#L5-L6

import Mathlib
import Definitions.hex_83.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqAlgebraMapOfIntegralAtHeightOnePrimes
import Definitions.hex_9e.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqAlgebraMapOfIntegralAtHeightOnePrimesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators Matrix ComplexConjugate
open Polynomial

theorem GlobalTheory.T.exists_eq_algebraMap_of_integral_at_height_one_primes : ∀ (R : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [IsNoetherianRing R] (t : FractionRing R), (∀ (p : Ideal R) [p.IsPrime], p.height = 1 → ∃ a b : R, b ∉ p ∧ t * algebraMap R (FractionRing R) b = algebraMap R (FractionRing R) a) → ∃ a : R, algebraMap R (FractionRing R) a = t := by sorry
