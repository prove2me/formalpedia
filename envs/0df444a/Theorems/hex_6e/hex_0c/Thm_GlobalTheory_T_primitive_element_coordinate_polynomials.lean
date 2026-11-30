-- Prove2me | Theorems.hex_6e.hex_0c.Thm_GlobalTheory_T_primitive_element_coordinate_polynomials
-- name    : GlobalTheory.T.primitive_element_coordinate_polynomials
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:32:24.863322+00:00
-- url     : https://prove2.me/theorems/6e0c01dc-7edb-542e-8fd7-753535be0990
-- title:
--   T: primitive element coordinate polynomials
-- statement:
--   The T construction uses the primitive element coordinate polynomials property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimitiveElementCoordinatePolynomialsStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimitiveElementCoordinatePolynomialsStatement.lean#L6-L7

import Mathlib
import Definitions.hex_d0.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveElementCoordinatePolynomials
import Mathlib
import Definitions.hex_08.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveElementCoordinatePolynomialsStatement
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

theorem GlobalTheory.T.primitive_element_coordinate_polynomials : ∀ (k C : Type) [Field k] [Field C] [Algebra k C] (d m : ℕ) (t : Fin d → C) (θ : C) (x : Fin m → C), IsAlgebraic (IntermediateField.adjoin k (Set.range t)) θ → (∀ j, x j ∈ IntermediateField.adjoin (IntermediateField.adjoin k (Set.range t)) {θ}) → ∃ (Δ : MvPolynomial (Fin d) k) (Q : Fin m → Polynomial (MvPolynomial (Fin d) k)), MvPolynomial.aeval t Δ ≠ 0 ∧ ∀ j, Polynomial.eval₂ (MvPolynomial.aeval t).toRingHom θ (Q j) = MvPolynomial.aeval t Δ * x j := by sorry
