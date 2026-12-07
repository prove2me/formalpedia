-- Prove2me | Theorems.hex_7f.hex_d4.Thm_QuantumLTF_Membership_Supplement_qht_bulk_profile_properties
-- name    : QuantumLTF.Membership.Supplement.qht_bulk_profile_properties
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-07T16:03:56.476951+00:00
-- url     : https://prove2.me/theorems/7fd4897d-9a63-5a10-9ae1-52a5e3e4e966
-- title:
--   Uniform analytic bounds for the explicit Hermite proposal
-- statement:
--   The explicit compact proposal is twice continuously differentiable. Its norm is uniformly bounded, its oscillator energy and second derivative norms grow at most linearly in the degree, and its amplitude has the expected turning-point scale. Its signed overlap with the requested Hermite wave is bounded below by a positive constant, uniformly in the degree.
-- source:
--   Jain et al., Efficient Quantum Hermite Transform, https://arxiv.org/abs/2510.04929, Lemmas 20–23

import Definitions.hex_7a.hex_73.Def_Section5Verified_HermiteTaggedPreparation
import Definitions.hex_b4.hex_92.Def_Section5Verified_HermiteProposalProfile
open QAlgorithms QuantumLTF.Example QuantumLTF.Membership QuantumLTF.Membership.Supplement Thm49Primitives MeasureTheory Section5Verified.HermiteProposal

theorem QuantumLTF.Membership.Supplement.qht_bulk_profile_properties :
    ∃ (K : ℕ) (b R H S A : ℝ), 0 < b ∧ 0 < R ∧ 0 < H ∧ 0 < S ∧ 0 < A ∧
      ∀ k : ℕ,
        let f := bulkProfile K k
        ContDiff ℝ 2 f ∧ HasCompactSupport f ∧
        (∫ x, (f x)^2) ≤ R^2 ∧
        Real.sqrt (∫ x, (-deriv (deriv f) x+(x^2/4-1/2)*f x)^2) ≤ H*((k:ℝ)+1) ∧
        Real.sqrt (∫ x, (deriv (deriv f) x)^2) ≤ S*((k:ℝ)+1) ∧
        (∀ x, |f x| ≤ A/Real.sqrt (Real.sqrt (bulkLambda k))) ∧
        b ≤ ∫ x, section5_hermite_wave k x*f x := by sorry
