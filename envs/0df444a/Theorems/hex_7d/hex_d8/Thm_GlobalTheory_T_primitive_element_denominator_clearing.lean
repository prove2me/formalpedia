-- Prove2me | Theorems.hex_7d.hex_d8.Thm_GlobalTheory_T_primitive_element_denominator_clearing
-- name    : GlobalTheory.T.primitive_element_denominator_clearing
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:32:57.571315+00:00
-- url     : https://prove2.me/theorems/7dd8e151-7869-44f9-b847-dd2a05284fdc
-- title:
--   T: primitive element denominator clearing
-- statement:
--   The T construction uses the primitive element denominator clearing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimitiveElementDenominatorClearingStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimitiveElementDenominatorClearingStatement.lean#L6-L7

import Mathlib
import Definitions.hex_b1.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveElementDenominatorClearing
import Mathlib
import Definitions.hex_2e.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveElementDenominatorClearingStatement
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

theorem GlobalTheory.T.primitive_element_denominator_clearing : ∀ (k C : Type) [Field k] [Field C] [Algebra k C] (m d : ℕ) (a : Fin m → C) (t : Fin d → C) (θ : C) (P : Polynomial (MvPolynomial (Fin d) k)) (Δ : MvPolynomial (Fin d) k) (Q : Fin m → Polynomial (MvPolynomial (Fin d) k)), MvPolynomial.aeval t Δ ≠ 0 → (∀ j, Polynomial.eval₂ (MvPolynomial.aeval t).toRingHom θ (Q j) = MvPolynomial.aeval t Δ * a j) → (∀ R : Polynomial (MvPolynomial (Fin d) k), Polynomial.eval₂ (MvPolynomial.aeval t).toRingHom θ R = 0 → P ∣ R) → ∀ (B : Type) [Field B] [Algebra k B] (t' : Fin d → B) (θ' : B), MvPolynomial.aeval t' Δ ≠ 0 → Polynomial.eval₂ (MvPolynomial.aeval t').toRingHom θ' P = 0 → ∃ f : Algebra.adjoin k (Set.range a) →ₐ[k] B, ∀ j, Polynomial.eval₂ (MvPolynomial.aeval t').toRingHom θ' (Q j) = MvPolynomial.aeval t' Δ * f ⟨a j, Algebra.subset_adjoin (Set.mem_range_self j)⟩ := by sorry
