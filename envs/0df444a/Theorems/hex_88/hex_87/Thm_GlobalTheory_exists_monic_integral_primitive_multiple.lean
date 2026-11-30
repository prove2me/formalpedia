-- Prove2me | Theorems.hex_88.hex_87.Thm_GlobalTheory_exists_monic_integral_primitive_multiple
-- name    : GlobalTheory.exists_monic_integral_primitive_multiple
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:25:45.126555+00:00
-- url     : https://prove2.me/theorems/88874e1a-fe22-577c-b822-19db1867248b
-- title:
--   Global Theory: exists monic integral primitive multiple
-- statement:
--   The Global Theory construction uses the exists monic integral primitive multiple property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MonicPolynomialPrimitiveOverBasis.lean#L7-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MonicPolynomialPrimitiveOverBasis.lean#L7-L45

import Mathlib
import Definitions.hex_82.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonicPolynomialPrimitiveOverBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory
open IntermediateField.algebraAdjoinAdjoin

theorem GlobalTheory.exists_monic_integral_primitive_multiple : ∀ (k C : Type) [Field k] [Field C] [Algebra k C] (d : ℕ) (t : Fin d → C) (α : C), AlgebraicIndependent k t → IsAlgebraic (IntermediateField.adjoin k (Set.range t)) α → ∃ (θ : C) (P : Polynomial (MvPolynomial (Fin d) k)), P.Monic ∧ Polynomial.eval₂ (MvPolynomial.aeval t).toRingHom θ P = 0 ∧ IsAlgebraic (IntermediateField.adjoin k (Set.range t)) θ ∧ α ∈ IntermediateField.adjoin (IntermediateField.adjoin k (Set.range t)) {θ} ∧ ∀ R : Polynomial (MvPolynomial (Fin d) k), Polynomial.eval₂ (MvPolynomial.aeval t).toRingHom θ R = 0 → P ∣ R := by sorry
