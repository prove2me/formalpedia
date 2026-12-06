-- Prove2me | Theorems.hex_bd.hex_88.Thm_GlobalTheory_T_exists_unitary_piece_bounded_weights_of_quadratic
-- name    : GlobalTheory.T.exists_unitary_piece_bounded_weights_of_quadratic
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:31:49.016544+00:00
-- url     : https://prove2.me/theorems/bd886072-c3e8-573a-af29-4edcc907d891
-- title:
--   T: exists unitary piece bounded weights of quadratic
-- statement:
--   The T construction uses the exists unitary piece bounded weights of quadratic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryPieceBoundedWeightsOfQuadraticStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryPieceBoundedWeightsOfQuadraticStatement.lean#L7-L8

import Mathlib
import Definitions.hex_c9.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryPieceBoundedWeightsOfQuadratic
import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_ec.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryPieceBoundedWeightsOfQuadraticStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.HoweR
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_unitary_piece_bounded_weights_of_quadratic : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (s : ι → Bool) (α β α' β' : ℂ), ∃ R : ℝ, ∀ (M : Type) [AddCommGroup M] [Module ℂ M] (F : ι → ι → Module.End ℂ M), Nontrivial M → IsGl F → (∀ a b, qop F α β a b = 0) → (∀ a b, qop (negT F) α' β' a b = 0) → LocU s F → ∃ U : Submodule ℂ M, U ≠ ⊥ ∧ UnitOn s F U ∧ ∀ a, ∀ u ∈ U, u ≠ 0 → ∀ m : ℂ, F a a u = m • u → |m.re| ≤ R := by sorry
