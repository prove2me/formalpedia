-- Prove2me | Theorems.hex_97.hex_cd.Thm_HKOT23_finite_tomography_matrix_and_decoder
-- name    : HKOT23.finite_tomography_matrix_and_decoder
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-03T19:03:56.462473+00:00
-- url     : https://prove2.me/theorems/97cdbea4-9f9b-57d9-93f5-dff35f212bed
-- title:
--   Finite tomography supplies a concentrated matrix estimate and a rounded power column
-- statement:
--   Realize the finite-randomness basis sampler, Hermitian matrix estimator, and reversible power-column decoder at the sample, gate, word-length and seed budgets of the finite HKOT interface. Valid decoder transcripts identify a largest column of a common power and preserve that column to relative error √τ/48. For every unit input, the Born mass of valid transcripts whose matrix estimate is within √τ/1000 of the rank-one projector is at least 1−d⁻¹⁰⁰. No output-fidelity bound is assumed.
-- source:
--   Haah, Kothari, O’Donnell and Tang, Query-optimal estimation of unitary channels in diamond distance, arXiv:2302.14066v2, Appendix C, matrix estimation, approximate unitary designs and finite-precision classical processing. The rounded power-column reconstruction is a concrete implementation choice.

import Mathlib
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_00.hex_ae.Def_Section5Verified_Section5PowerColumnRecovery

set_option autoImplicit false
open QAlgorithms QuantumLTF.Membership Matrix ContinuousLinearMap InnerProductSpace

open Classical in
theorem HKOT23.finite_tomography_matrix_and_decoder :
    ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ,
      ∀ b : ℕ, 1 ≤ b → ∀ τ : ℝ, 0 < τ → τ ≤ 1/2 →
      ∃ (m : ℕ) (P : HKOT23.PureTomography b m),
        P.HasSelectionSemantics ∧
        (m : ℝ) ≤ C*(2:ℝ)^b/τ ∧
        (P.seedBits : ℝ) ≤ C*(2:ℝ)^b/τ*(b+1)^k*(1+Real.log (1/τ)) ∧
        (∀ r j, ((P.basisCircuit r j).size : ℝ) ≤ C*(b+1)^k*(1+Real.log (1/τ))) ∧
        (P.selection.size : ℝ)+(P.seedBits : ℝ) ≤ C*(m:ℝ)*(b+1)^k*(1+Real.log (1/τ)) ∧
        (P.post.size : ℝ) ≤ C*((2:ℝ)^b/τ)^k ∧
        (P.width : ℝ)+(P.fractionalBits : ℝ) ≤ C*(1+Real.log ((2:ℝ)^b/τ))^k ∧
        let d := 2^b
        let F := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (bitsEquivFin b)
        let Z := Qubits (P.seedBits+m*b+P.workspace)
        ∃ (kpow : ℕ) (A : Z → EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d))
          (jmax : Z → Fin d) (valid : Z → Prop),
          400*(d:ℝ)/Real.sqrt τ ≤ (2:ℝ)^(kpow+1) ∧
          (∀ z, valid z → IsSelfAdjoint (A z) ∧
            (∀ i, ‖((A z)^(kpow+1)) (section5_coordinate_ket i)‖ ≤
              ‖((A z)^(kpow+1)) (section5_coordinate_ket (jmax z))‖) ∧
            ‖F (P.rawEstimate z) - ((A z)^(kpow+1)) (section5_coordinate_ket (jmax z))‖ ≤
              (Real.sqrt τ/48) * ‖((A z)^(kpow+1)) (section5_coordinate_ket (jmax z))‖) ∧
          ∀ u : EuclideanSpace ℂ (Qubits b), ‖u‖=1 →
            1-((2:ℝ)^b)⁻¹^100 ≤
              (Fintype.card (Qubits P.seedBits) : ℝ)⁻¹ *
                ∑ r : Qubits P.seedBits, ∑ x : Fin m → Qubits b,
                  (∏ j, Complex.normSq (((P.basisCircuit r j).unitary *ᵥ u.ofLp) (x j))) *
                    ∑ z : Z,
                      if valid z ∧ ‖A z-rankOne ℂ (F u) (F u)‖ ≤ Real.sqrt τ/1000
                      then Complex.normSq (P.post.unitary z (P.input r x)) else 0 := by sorry
