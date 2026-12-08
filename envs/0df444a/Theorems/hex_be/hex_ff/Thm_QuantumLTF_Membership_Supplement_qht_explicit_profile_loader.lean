-- Prove2me | Theorems.hex_be.hex_ff.Thm_QuantumLTF_Membership_Supplement_qht_explicit_profile_loader
-- name    : QuantumLTF.Membership.Supplement.qht_explicit_profile_loader
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-07T16:03:55.085423+00:00
-- url     : https://prove2.me/theorems/beff71c7-5596-5663-8fd4-6b9b24f38c04
-- title:
--   Cubic-size reversible loader for the explicit Hermite profile
-- statement:
--   For a fixed small-degree cutoff and normalization bound, construct a single degree-controlled circuit that loads the grid samples of the explicit compact Hermite proposal in its clean branch. A constant scale factor keeps the signed amplitudes bounded. Uniformly for the requested degrees, the sampling error is at most the scaled tolerance, with cubic gate and active-width cost in the grid bit length.
-- source:
--   Jain et al., Efficient Quantum Hermite Transform, https://arxiv.org/abs/2510.04929, Lemmas 20–23

import Definitions.hex_7a.hex_73.Def_Section5Verified_HermiteTaggedPreparation
import Definitions.hex_b4.hex_92.Def_Section5Verified_HermiteProposalProfile
open QAlgorithms QuantumLTF.Example QuantumLTF.Membership QuantumLTF.Membership.Supplement Thm49Primitives MeasureTheory Section5Verified.HermiteProposal

theorem QuantumLTF.Membership.Supplement.qht_explicit_profile_loader :
    ∀ (K : ℕ) (B η : ℝ), 0 < B → 0 < η →
      (∀ k x, |bulkProfile K k x| ≤ B/Real.sqrt (Real.sqrt (bulkLambda k))) →
      ∃ γ G C : ℝ, 0 < γ ∧ 0 < G ∧ 0 < C ∧
        ∀ D q : ℕ, 2 ≤ D → D ≤ 2^q →
        ∀ δ : ℝ, 0 < δ → δ < 1/2 → Real.log (1/δ) < D →
          G*(D:ℝ)^(9/4:ℝ)*(1/δ)^(13/4:ℝ) ≤ (2:ℝ)^q →
          ∃ (a : ℕ) (A : Circuit gates12 (q+(q+a))),
            qhtPreservesTag A ∧ ((A.size+2*q+a+1 : ℕ):ℝ) ≤ C*Real.log ((2:ℝ)^q)^3 ∧
            ∀ k : Fin D, ‖qhtGoodSamples A k‖ ≤ 1 ∧
              ‖qhtGoodSamples A k - (WithLp.toLp 2 fun z : Qubits q =>
                ((Real.sqrt (gridSpacing (2^q))*(γ*bulkProfile K k (scalarGrid z)) : ℝ) : ℂ))‖ ≤ γ*η*δ := by sorry
