-- Prove2me | Theorems.hex_6b.hex_6d.Thm_GlobalTheory_specialisation_clear_denominators
-- name    : GlobalTheory.specialisation_clear_denominators
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:41:31.932008+00:00
-- url     : https://prove2.me/theorems/6b6d285e-a61f-4886-91bc-409a3442c772
-- title:
--   Global Theory: specialisation clear denominators
-- statement:
--   The Global Theory construction uses the specialisation clear denominators property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimitiveElementDenominatorClearing.lean#L6-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimitiveElementDenominatorClearing.lean#L6-L41

import Mathlib
import Definitions.hex_b1.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveElementDenominatorClearing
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

theorem GlobalTheory.specialisation_clear_denominators {k C : Type} [Field k] [Field C] [Algebra k C] {m d : ℕ}
    (a : Fin m → C) (t : Fin d → C) (θ : C) (Δ : MvPolynomial (Fin d) k)
    (Q : Fin m → Polynomial (MvPolynomial (Fin d) k))
    (hQ : ∀ j, Polynomial.eval₂ (MvPolynomial.aeval t).toRingHom θ (Q j) = MvPolynomial.aeval t Δ * a j)
    {B : Type} [Field B] [Algebra k B] (t' : Fin d → B) (θ' : B) (b : Fin m → B)
    (hb : ∀ j, Polynomial.eval₂ (MvPolynomial.aeval t').toRingHom θ' (Q j) = MvPolynomial.aeval t' Δ * b j)
    (H : MvPolynomial (Fin m) k) :
    ∃ (N : ℕ) (R : Polynomial (MvPolynomial (Fin d) k)),
      Polynomial.eval₂ (MvPolynomial.aeval t).toRingHom θ R =
          MvPolynomial.aeval t Δ ^ N * MvPolynomial.aeval a H ∧
      Polynomial.eval₂ (MvPolynomial.aeval t').toRingHom θ' R =
          MvPolynomial.aeval t' Δ ^ N * MvPolynomial.aeval b H := by sorry
