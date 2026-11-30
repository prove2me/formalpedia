-- Prove2me | Theorems.hex_a5.hex_41.Thm_GlobalTheory_fg_field_structure_specialisation
-- name    : GlobalTheory.fg_field_structure_specialisation
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:27:00.782612+00:00
-- url     : https://prove2.me/theorems/a54168da-210e-41b4-aaea-1c72d3a11b88
-- title:
--   Global Theory: fg field structure specialisation
-- statement:
--   The Global Theory construction uses the fg field structure specialisation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialSystemSpecialization.lean#L11-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialSystemSpecialization.lean#L11-L22

import Mathlib
import Definitions.hex_1e.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTranscendenceBasisAlgebraicStatement
import Definitions.hex_96.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveElementFiniteAlgebraicStatement
import Definitions.hex_fa.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonicPolynomialPrimitiveOverBasisStatement
import Definitions.hex_08.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveElementCoordinatePolynomialsStatement
import Definitions.hex_2e.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveElementDenominatorClearingStatement
import Definitions.hex_52.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialSystemSpecialization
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

theorem GlobalTheory.fg_field_structure_specialisation : ∀ (k C : Type) [Field k] [CharZero k] [Field C] [Algebra k C] (m : ℕ) (a : Fin m → C), ∃ (d : ℕ) (t : Fin d → C) (θ : C) (P : Polynomial (MvPolynomial (Fin d) k)) (Δ : MvPolynomial (Fin d) k) (Q : Fin m → Polynomial (MvPolynomial (Fin d) k)), P.Monic ∧ Polynomial.eval₂ (MvPolynomial.aeval t).toRingHom θ P = 0 ∧ MvPolynomial.aeval t Δ ≠ 0 ∧ (∀ j, Polynomial.eval₂ (MvPolynomial.aeval t).toRingHom θ (Q j) = MvPolynomial.aeval t Δ * a j) ∧ ∀ (B : Type) [Field B] [Algebra k B] (t' : Fin d → B) (θ' : B), MvPolynomial.aeval t' Δ ≠ 0 → Polynomial.eval₂ (MvPolynomial.aeval t').toRingHom θ' P = 0 → ∃ f : Algebra.adjoin k (Set.range a) →ₐ[k] B, ∀ j, Polynomial.eval₂ (MvPolynomial.aeval t').toRingHom θ' (Q j) = MvPolynomial.aeval t' Δ * f ⟨a j, Algebra.subset_adjoin (Set.mem_range_self j)⟩ := by sorry
