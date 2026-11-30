-- Prove2me | Theorems.hex_b5.hex_30.Thm_GlobalTheory_T_exists_degree_lt_two_correction_simple_zero
-- name    : GlobalTheory.T.exists_degree_lt_two_correction_simple_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:19:08.538108+00:00
-- url     : https://prove2.me/theorems/b530ea39-f9fe-49d5-af54-d4a876c46660
-- title:
--   T: exists degree lt two correction simple zero
-- statement:
--   The T construction uses the exists degree lt two correction simple zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDegreeLtTwoCorrectionSimpleZeroStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDegreeLtTwoCorrectionSimpleZeroStatement.lean#L5-L6

import Mathlib
import Definitions.hex_67.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDegreeLtTwoCorrectionSimpleZero
import Definitions.hex_c7.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDegreeLtTwoCorrectionSimpleZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_degree_lt_two_correction_simple_zero : ∀ (k A : Type) [Field k] [IsAlgClosed k] [CharZero k] [CommRing A] [IsDedekindDomain A] [Algebra k A] [Algebra k[X] A] [IsScalarTower k k[X] A] [Module.Finite k[X] A] [Module.Free k[X] A] (n : ℕ) (b : Module.Basis (Fin n) k[X] A) (P₀ : Ideal A) (w : A), P₀.IsMaximal → ∃ p : Fin n → k[X], (∀ i, (p i).degree < (2 : ℕ)) ∧ w + ∑ i, p i • b i ∈ P₀ ∧ w + ∑ i, p i • b i ∉ P₀ ^ 2 := by sorry
