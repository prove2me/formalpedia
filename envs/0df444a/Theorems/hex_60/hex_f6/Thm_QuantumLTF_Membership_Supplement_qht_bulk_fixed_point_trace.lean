-- Prove2me | Theorems.hex_60.hex_f6.Thm_QuantumLTF_Membership_Supplement_qht_bulk_fixed_point_trace
-- name    : QuantumLTF.Membership.Supplement.qht_bulk_fixed_point_trace
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-08T10:21:12.481476+00:00
-- url     : https://prove2.me/theorems/60f6b9bf-746d-5ed7-af06-2d15b3656f89
-- title:
--   Linear-size finite-word arithmetic trace for the Hermite loading profile
-- statement:
--   Fix the low-degree cutoff and the tolerance for the sampled Hermite profile. For a register of $q$ sample bits, construct a straight-line integer program using linearly many arithmetic steps, with linearly many magnitude bits per register. On each degree and sample in the centered bucket, the program must satisfy the finite-word bounds for every auxiliary coin input and return the comparison of the coin integer to a fixed threshold $T$ for that degree and sample.
--
--   Writing $b$ for the number of uniform coin bits and $a$ for the scaled Hermite amplitude, the required threshold error is
--   $$
--   \left|\frac{2T}{2^b}-1-a\right|\leq \gamma\eta\delta.
--   $$
--   This formulation specifies the scalar evaluation and its precision without requiring any quantum operations. A separate gate construction implements the integer program as a Boolean circuit and evaluates the resulting signed mean.
-- source:
--   Jain et al., Efficient Quantum Hermite Transform, https://arxiv.org/abs/2510.04929, Lemma 23 and its proof

import Definitions.hex_7a.hex_73.Def_Section5Verified_HermiteTaggedPreparation
import Definitions.hex_b4.hex_92.Def_Section5Verified_HermiteProposalProfile
import Definitions.hex_68.hex_65.Def_Section5Verified_HermiteArithmetic
open QAlgorithms QuantumLTF.Example Section5Verified.HermiteProposal

theorem QuantumLTF.Membership.Supplement.qht_bulk_fixed_point_trace :
    ∀ (K : ℕ) (B η γ : ℝ), 0 < B → 0 < η → 0 < γ → γ ≤ 1/(10*B) →
      (∀ k x, |bulkProfile K k x| ≤ B/Real.sqrt (Real.sqrt (bulkLambda k))) →
      ∃ (A W M : ℕ), ∀ D q : ℕ, 2 ≤ D → 16*D ≤ 2^q →
        ∀ δ : ℝ, (2:ℝ)⁻¹^q ≤ δ → δ < 1/2 →
          ∃ (b r : ℕ) (is : List Section5Verified.HermiteArithmetic.Instruction) (out : ℕ)
            (T : Fin D → Qubits q → ℕ),
            3 ≤ r ∧ q ≤ r*2 ∧ b ≤ r*2 ∧ b ≤ A*(q+1) ∧ r*2+1 ≤ W*(q+1) ∧
            is.length ≤ M*(q+1) ∧
            ∀ (k : Fin D) (z : Qubits q),
              let w := (q+(k.val+1).log2)/2+2
              2^(q-1) ≤ bitsValue z+2^(w-1) ∧ bitsValue z < 2^(q-1)+2^(w-1) →
                T k z ≤ 2^b ∧
                |2*(T k z:ℝ)/(2:ℝ)^b-1 -
                  Real.sqrt (((2:ℝ)^w)*gridSpacing (2^q))*(γ*bulkProfile K k (scalarGrid z))| ≤ γ*η*δ ∧
                ∀ coins : Qubits b,
                  let u := Section5Verified.HermiteArithmetic.initial k.val z coins
                  Section5Verified.HermiteArithmetic.safe (r*2) u is ∧
                    Section5Verified.HermiteArithmetic.run u is out =
                      if T k z ≤ bitsValue coins then 1 else 0 := by sorry
