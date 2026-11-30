-- Prove2me | Theorems.hex_99.hex_ba.Thm_GlobalTheory_SquarefreeFibre_main
-- name    : GlobalTheory.SquarefreeFibre.main
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:03:41.07477+00:00
-- url     : https://prove2.me/theorems/99bafd66-aab5-4390-8ae9-cb2d2fdc82a2
-- title:
--   Squarefree Fibre: main
-- statement:
--   The Squarefree Fibre construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsSquarefreePolyDistinctZerosOnCurve.lean#L25-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsSquarefreePolyDistinctZerosOnCurve.lean#L25-L125

import Mathlib
import Definitions.hex_ed.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ReducedFibresAlmostAllStatement
import Definitions.hex_29.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSquarefreePolyDistinctZerosOnCurve
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.SquarefreeFibre

theorem GlobalTheory.SquarefreeFibre.main : ∀ (k A : Type) [Field k] [IsAlgClosed k] [CharZero k] [CommRing A] [IsDedekindDomain A] [Algebra k A] [Algebra k[X] A] [IsScalarTower k k[X] A] [Module.Finite k[X] A] [Module.Free k[X] A] (g : A) (s : ℕ), g ≠ 0 → ∃ (q : k[X]) (r : ℕ) (Q : Fin r → Ideal A), q.Monic ∧ q.natDegree = s ∧ (∀ i, (Q i).IsMaximal) ∧ Function.Injective Q ∧ (∀ i, g ∉ Q i) ∧ Ideal.span {algebraMap k[X] A q} = ∏ i, Q i := by sorry
