-- Prove2me | Theorems.hex_93.hex_ae.Thm_GlobalTheory_exists_approx_point_of_denseRange
-- name    : GlobalTheory.exists_approx_point_of_denseRange
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:20:17.891261+00:00
-- url     : https://prove2.me/theorems/93ae9afb-051f-40fe-8ef6-e0f732499c3c
-- title:
--   Global Theory: exists approx point of dense Range
-- statement:
--   The Global Theory construction uses the exists approx point of dense Range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PAdicAlgebraicApproximation.lean#L27-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PAdicAlgebraicApproximation.lean#L27-L106

import Mathlib
import Definitions.hex_e7.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicAlgebraicApproximation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Topology
open GlobalTheory.HypersurfaceApprox

theorem GlobalTheory.exists_approx_point_of_denseRange : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (E : Type) [Field E] [IsAlgClosed E] [Algebra K E] (ι : E →+* ℂ_[p]), DenseRange ι → ∀ [Algebra K ℂ_[p]], ι.comp (algebraMap K E) = algebraMap K ℂ_[p] → ∀ (d m : ℕ) (t : Fin d → ℂ_[p]) (θ : ℂ_[p]) (P : Polynomial (MvPolynomial (Fin d) K)) (Δ : MvPolynomial (Fin d) K) (Q : Fin m → Polynomial (MvPolynomial (Fin d) K)) (η : ℝ), 0 < η → P.Monic → Polynomial.eval₂ (MvPolynomial.aeval t).toRingHom θ P = 0 → MvPolynomial.aeval t Δ ≠ 0 → ∃ (t' : Fin d → E) (θ' : E), MvPolynomial.aeval t' Δ ≠ 0 ∧ Polynomial.eval₂ (MvPolynomial.aeval t').toRingHom θ' P = 0 ∧ ∀ j, ‖ι (Polynomial.eval₂ (MvPolynomial.aeval t').toRingHom θ' (Q j)) / ι (MvPolynomial.aeval t' Δ) - Polynomial.eval₂ (MvPolynomial.aeval t).toRingHom θ (Q j) / MvPolynomial.aeval t Δ‖ < η := by sorry
