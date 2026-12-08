-- Prove2me | Theorems.hex_62.hex_27.Thm_QuantumLTF_Membership_Supplement_qht_projected_tagged_proposal
-- name    : QuantumLTF.Membership.Supplement.qht_projected_tagged_proposal
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-07T11:43:41.119779+00:00
-- url     : https://prove2.me/theorems/62273061-ef2f-5992-8ab7-0d95c795f785
-- title:
--   Coherent filtered Hermite proposal with a constant positive successful amplitude
-- statement:
--   Construct a circuit whose successful data slice approximates a positive multiple of the normalized grid Hermite wave, coherently in the degree tag. The multiple is uniformly bounded below. Only the successful slice is constrained in norm, so this is the proposal and spectral projection stage before amplitude amplification.
-- source:
--   Jain et al., Efficient Quantum Hermite Transform, arXiv:2510.04929, Lemmas 21–27. Formalization for Theorem 5.2 of arXiv:2609.40331.

import Mathlib
import Definitions.hex_7a.hex_73.Def_Section5Verified_HermiteTaggedPreparation
import Definitions.hex_d5.hex_1c.Def_QAlgorithms_Defs_Hamiltonian
open QAlgorithms QuantumLTF.Membership QuantumLTF.Example QuantumLTF.Membership.Supplement Thm49Primitives Polynomial
open scoped InnerProductSpace
set_option autoImplicit false

theorem QuantumLTF.Membership.Supplement.qht_projected_tagged_proposal :
    ∃ Cg Cp b : ℝ, 0 < Cg ∧ 0 < Cp ∧ 0 < b ∧ b < 1 ∧
      ∀ D q : ℕ, 2 ≤ D → D ≤ 2^q →
      ∀ δ : ℝ, 0 < δ → δ < 1/2 → Real.log (1/δ) < D →
        Cg*(D:ℝ)^(9/4:ℝ)*(1/δ)^(13/4:ℝ) ≤ (2:ℝ)^q →
        ∃ (a : ℕ) (A : Circuit gates12 (q+(q+a))),
          qhtPreservesTag A ∧
          ((A.size+2*q+a+1 : ℕ):ℝ) ≤ Cp*Real.log ((2:ℝ)^q)^3 ∧
          ∀ k : Fin D,
            ∃ (v : EuclideanSpace ℂ (Qubits q)) (s : ℝ),
              b ≤ s ∧ ‖v‖ = 1 ∧
              discreteHermiteKet q k = ((‖discreteHermiteKet q k‖:ℝ):ℂ) • v ∧
              ‖qhtGoodSamples A k‖ ≤ 1 ∧
              ‖qhtGoodSamples A k-(s:ℂ) • v‖ ≤ b*δ/64 := by sorry
