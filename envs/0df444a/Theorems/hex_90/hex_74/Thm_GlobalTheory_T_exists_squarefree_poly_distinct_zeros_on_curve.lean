-- Prove2me | Theorems.hex_90.hex_74.Thm_GlobalTheory_T_exists_squarefree_poly_distinct_zeros_on_curve
-- name    : GlobalTheory.T.exists_squarefree_poly_distinct_zeros_on_curve
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:19:33.987632+00:00
-- url     : https://prove2.me/theorems/9074d6e5-7f7a-4882-9a80-e8c9864f721d
-- title:
--   T: exists squarefree poly distinct zeros on curve
-- statement:
--   The T construction uses the exists squarefree poly distinct zeros on curve property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsSquarefreePolyDistinctZerosOnCurveStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsSquarefreePolyDistinctZerosOnCurveStatement.lean#L5-L6

import Mathlib
import Definitions.hex_29.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSquarefreePolyDistinctZerosOnCurve
import Definitions.hex_f1.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSquarefreePolyDistinctZerosOnCurveStatement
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

theorem GlobalTheory.T.exists_squarefree_poly_distinct_zeros_on_curve : ∀ (k A : Type) [Field k] [IsAlgClosed k] [CharZero k] [CommRing A] [IsDedekindDomain A] [Algebra k A] [Algebra k[X] A] [IsScalarTower k k[X] A] [Module.Finite k[X] A] [Module.Free k[X] A] (g : A) (s : ℕ), g ≠ 0 → ∃ (q : k[X]) (r : ℕ) (Q : Fin r → Ideal A), q.Monic ∧ q.natDegree = s ∧ (∀ i, (Q i).IsMaximal) ∧ Function.Injective Q ∧ (∀ i, g ∉ Q i) ∧ Ideal.span {algebraMap k[X] A q} = ∏ i, Q i := by sorry
