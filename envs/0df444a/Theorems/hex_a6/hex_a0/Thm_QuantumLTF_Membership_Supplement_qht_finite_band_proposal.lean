-- Prove2me | Theorems.hex_a6.hex_a0.Thm_QuantumLTF_Membership_Supplement_qht_finite_band_proposal
-- name    : QuantumLTF.Membership.Supplement.qht_finite_band_proposal
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-07T15:14:56.128325+00:00
-- url     : https://prove2.me/theorems/a6a0faae-c9e9-58ac-8e5f-66a6be70ff35
-- title:
--   Reversible finite-band Hermite proposal
-- statement:
--   At the Hermite grid scale, construct one circuit whose first register coherently selects the degree. Its clean branch has a positive, uniformly lower-bounded coefficient in its requested Hermite mode. The branch is within $b\delta/128$ of a sampled Hermite expansion on the finite energy window, with a uniformly bounded coefficient norm. Include layout and workspace in the cubic logarithmic bound. The required finite band is within the range of the verified oscillator eigenphase bound.
-- source:
--   Jain et al., Efficient Quantum Hermite Transform, https://arxiv.org/abs/2510.04929, Lemmas 20–23

import Definitions.hex_7a.hex_73.Def_Section5Verified_HermiteTaggedPreparation
open QAlgorithms QuantumLTF.Example QuantumLTF.Membership QuantumLTF.Membership.Supplement Thm49Primitives

theorem QuantumLTF.Membership.Supplement.qht_finite_band_proposal :
    ∃ G C b R : ℝ, 0 < G ∧ 0 < C ∧ 0 < b ∧ b < 1 ∧ 0 < R ∧
      ∀ D q : ℕ, 2 ≤ D → D ≤ 2^q →
      ∀ δ : ℝ, 0 < δ → δ < 1/2 → Real.log (1/δ) < D →
        G*(D:ℝ)^(9/4:ℝ)*(1/δ)^(13/4:ℝ) ≤ (2:ℝ)^q →
        ∃ (L a : ℕ) (A : Circuit gates12 (q+(q+a))), ∃ hDL : D ≤ L,
          L ≤ 2^q ∧ (L:ℝ) ≤ ((2:ℝ)^q)^(4/9:ℝ) ∧
          qhtPreservesTag A ∧ ((A.size+2*q+a+1 : ℕ):ℝ) ≤ C*Real.log ((2:ℝ)^q)^3 ∧
          ∀ k : Fin D, ∃ (c : EuclideanSpace ℂ (Fin L)) (α : ℝ),
            ‖qhtGoodSamples A k‖ ≤ 1 ∧ ‖c‖ ≤ R ∧
            2*b ≤ α ∧ c (Fin.castLE hDL k) = (α:ℂ) ∧
            ‖qhtGoodSamples A k-∑ j : Fin L, c j • discreteHermiteKet q j‖ ≤ b*δ/128 := by sorry
