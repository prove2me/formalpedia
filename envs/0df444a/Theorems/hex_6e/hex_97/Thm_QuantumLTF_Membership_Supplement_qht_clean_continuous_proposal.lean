-- Prove2me | Theorems.hex_6e.hex_97.Thm_QuantumLTF_Membership_Supplement_qht_clean_continuous_proposal
-- name    : QuantumLTF.Membership.Supplement.qht_clean_continuous_proposal
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-07T15:36:58.29849+00:00
-- url     : https://prove2.me/theorems/6e97e1b6-abe9-5613-b56e-7e84198b202c
-- title:
--   Reversible loading of compact Hermite proposals
-- statement:
--   Construct a coherent circuit which loads the samples of a real, compactly supported twice differentiable proposal on the clean branch. The tag is the requested Hermite degree. Uniformly for degrees below $D$, the proposal has bounded $L^2$ norm, its oscillator energy and second derivative norms are $O(D)$, and its overlap with the requested Hermite mode is positive and uniformly bounded below. For an admissible grid, the joint gate and active-width cost is cubic in the number of grid bits and the branch error is at most $b\delta/256$.
-- source:
--   Jain et al., Efficient Quantum Hermite Transform, https://arxiv.org/abs/2510.04929, Lemmas 20–23

import Definitions.hex_7a.hex_73.Def_Section5Verified_HermiteTaggedPreparation
import Definitions.hex_64.hex_16.Def_Section5Verified_Section5HermiteWavefunctions
open QAlgorithms QuantumLTF.Example QuantumLTF.Membership QuantumLTF.Membership.Supplement Thm49Primitives MeasureTheory

theorem QuantumLTF.Membership.Supplement.qht_clean_continuous_proposal :
    ∃ G C b R H S : ℝ, 0 < G ∧ 0 < C ∧ 0 < b ∧ b < 1 ∧ 0 < R ∧ 0 < H ∧ 0 < S ∧
      ∀ D q : ℕ, 2 ≤ D → D ≤ 2^q →
      ∀ δ : ℝ, 0 < δ → δ < 1/2 → Real.log (1/δ) < D →
        G*(D:ℝ)^(9/4:ℝ)*(1/δ)^(13/4:ℝ) ≤ (2:ℝ)^q →
        ∃ (a : ℕ) (A : Circuit gates12 (q+(q+a))),
          qhtPreservesTag A ∧ ((A.size+2*q+a+1 : ℕ):ℝ) ≤ C*Real.log ((2:ℝ)^q)^3 ∧
          ∀ k : Fin D, ∃ f : ℝ → ℝ,
            ContDiff ℝ 2 f ∧ HasCompactSupport f ∧
            (∫ x, (f x)^2) ≤ R^2 ∧
            Real.sqrt (∫ x, (-deriv (deriv f) x+(x^2/4-1/2)*f x)^2) ≤ H*(D:ℝ) ∧
            Real.sqrt (∫ x, (deriv (deriv f) x)^2) ≤ S*(D:ℝ) ∧
            2*b ≤ (∫ x, section5_hermite_wave k x*f x) ∧
            ‖qhtGoodSamples A k‖ ≤ 1 ∧
            ‖qhtGoodSamples A k - (WithLp.toLp 2 fun z : Qubits q =>
                ((Real.sqrt (gridSpacing (2^q))*f (scalarGrid z) : ℝ) : ℂ))‖ ≤ b*δ/256 := by sorry
