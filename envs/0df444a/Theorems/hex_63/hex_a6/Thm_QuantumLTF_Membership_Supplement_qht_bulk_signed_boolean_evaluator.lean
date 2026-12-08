-- Prove2me | Theorems.hex_63.hex_a6.Thm_QuantumLTF_Membership_Supplement_qht_bulk_signed_boolean_evaluator
-- name    : QuantumLTF.Membership.Supplement.qht_bulk_signed_boolean_evaluator
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-07T19:41:19.670206+00:00
-- url     : https://prove2.me/theorems/63a67d39-b49a-56df-be59-980d55e96b78
-- title:
--   Cubic-size Boolean approximation of the signed Hermite loading profile
-- statement:
--   Fix a low-degree cutoff and a scale that bounds the reweighted profile by one half. Construct a Boolean circuit of cubic size in the grid register length whose signed mean on uniform auxiliary bits approximates the reweighted Hermite profile on the centered dyadic interval, simultaneously over all requested degrees and grid points. The permitted precision is inverse exponential in the register length, and the error is bounded pointwise by the prescribed scaled tolerance.
-- source:
--   Jain et al., Efficient Quantum Hermite Transform, https://arxiv.org/abs/2510.04929, Lemma 23

import Definitions.hex_7a.hex_73.Def_Section5Verified_HermiteTaggedPreparation
import Definitions.hex_b4.hex_92.Def_Section5Verified_HermiteProposalProfile
import Definitions.hex_ae.hex_fb.Def_QAlgorithms_Defs_Classical
open QAlgorithms QuantumLTF.Example QuantumLTF.Membership QuantumLTF.Membership.Supplement Thm49Primitives MeasureTheory Section5Verified.HermiteProposal

theorem QuantumLTF.Membership.Supplement.qht_bulk_signed_boolean_evaluator :
    ∀ (K : ℕ) (B η γ : ℝ), 0 < B → 0 < η → 0 < γ → γ ≤ 1/(10*B) →
      (∀ k x, |bulkProfile K k x| ≤ B/Real.sqrt (Real.sqrt (bulkLambda k))) →
      ∃ c : ℕ, ∀ D q : ℕ, 2 ≤ D → 16*D ≤ 2^q →
        ∀ δ : ℝ, (2:ℝ)⁻¹^q ≤ δ → δ < 1/2 →
          ∃ (b : ℕ) (C : BoolCircuit ((q+q)+b) 1), C.WellFormed ∧
            b+C.size ≤ c*(q+1)^3 ∧ ∀ (k : Fin D) (z : Qubits q),
          let w := (q+(k.val+1).log2)/2+2
          2^(q-1) ≤ bitsValue z+2^(w-1) ∧ bitsValue z < 2^(q-1)+2^(w-1) →
          ‖(((2:ℝ)^b:ℝ):ℂ)⁻¹*(∑ r : Qubits b,
              if C.eval (Fin.append (Fin.append (natToBits q k) z) r) 0 then (-1:ℂ) else 1) -
            ((Real.sqrt (((2:ℝ)^w)*gridSpacing (2^q))*(γ*bulkProfile K k (scalarGrid z)):ℝ):ℂ)‖ ≤ γ*η*δ := by sorry
