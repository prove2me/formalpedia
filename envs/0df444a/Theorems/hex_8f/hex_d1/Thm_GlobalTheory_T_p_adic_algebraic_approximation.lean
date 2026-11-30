-- Prove2me | Theorems.hex_8f.hex_d1.Thm_GlobalTheory_T_p_adic_algebraic_approximation
-- name    : GlobalTheory.T.p_adic_algebraic_approximation
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:30:03.465119+00:00
-- url     : https://prove2.me/theorems/8fd1dfa0-5856-4ee0-adcf-cb838111cc7e
-- title:
--   T: p adic algebraic approximation
-- statement:
--   The T construction uses the p adic algebraic approximation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PAdicAlgebraicApproximationStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PAdicAlgebraicApproximationStatement.lean#L6-L7

import Mathlib
import Definitions.hex_e7.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicAlgebraicApproximation
import Mathlib
import Definitions.hex_73.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicAlgebraicApproximationStatement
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

theorem GlobalTheory.T.p_adic_algebraic_approximation : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (E : Type) [Field E] [IsAlgClosed E] [Algebra K E] (ι : E →+* ℂ_[p]), DenseRange ι → ∀ [Algebra K ℂ_[p]], ι.comp (algebraMap K E) = algebraMap K ℂ_[p] → ∀ (d m : ℕ) (t : Fin d → ℂ_[p]) (θ : ℂ_[p]) (P : Polynomial (MvPolynomial (Fin d) K)) (Δ : MvPolynomial (Fin d) K) (Q : Fin m → Polynomial (MvPolynomial (Fin d) K)) (η : ℝ), 0 < η → P.Monic → Polynomial.eval₂ (MvPolynomial.aeval t).toRingHom θ P = 0 → MvPolynomial.aeval t Δ ≠ 0 → ∃ (t' : Fin d → E) (θ' : E), MvPolynomial.aeval t' Δ ≠ 0 ∧ Polynomial.eval₂ (MvPolynomial.aeval t').toRingHom θ' P = 0 ∧ ∀ j, ‖ι (Polynomial.eval₂ (MvPolynomial.aeval t').toRingHom θ' (Q j)) / ι (MvPolynomial.aeval t' Δ) - Polynomial.eval₂ (MvPolynomial.aeval t).toRingHom θ (Q j) / MvPolynomial.aeval t Δ‖ < η := by sorry
