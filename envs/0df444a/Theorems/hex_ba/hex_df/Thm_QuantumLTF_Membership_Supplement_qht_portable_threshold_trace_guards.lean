-- Prove2me | Theorems.hex_ba.hex_df.Thm_QuantumLTF_Membership_Supplement_qht_portable_threshold_trace_guards
-- name    : QuantumLTF.Membership.Supplement.qht_portable_threshold_trace_guards
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-08T12:55:39.81755+00:00
-- url     : https://prove2.me/theorems/badffe4f-7077-55da-a621-6b8c547c70c8
-- title:
--   Uniform intermediate magnitude and valid arithmetic domains in the Hermite trace
-- statement:
--   In the compiled threshold program every division has a positive divisor and every square root has a nonnegative argument. One polynomial in the fixed-point unit, the grid size and the Taylor length bounds every instruction input, uniformly over degrees, samples and coins. The exponent and coefficient may depend on the fixed cutoff and amplitude scale.
-- source:
--   Jain et al., Efficient Quantum Hermite Transform, https://arxiv.org/abs/2510.04929, proof of Lemma 23

import Definitions.hex_25.hex_3d.Def_Section5Verified_HermitePortableTrace
open QAlgorithms QuantumLTF.Example HermiteIntegerEvaluator Section5Verified.HermiteArithmetic HermiteArithmeticTrace

theorem QuantumLTF.Membership.Supplement.qht_portable_threshold_trace_guards :
  ∀ (K : ℕ) (γ : ℝ), 0 < γ → ∃ H e : ℕ,
    ∀ q p n r : ℕ, ∀ (hr : 3 ≤ r),
      4 ≤ q → 8 ≤ n → 2 ≤ p → (scale p:ℝ)⁻¹ ≤ 1/100 →
      ∀ k (z : Qubits q) (coins : Qubits p), k+1 ≤ 2^(q-4) →
        let C := constants q p n K γ
        let T := trace r K q p hr C
        let u := initial k z coins
        ∀ i : Fin T.2.code.length,
          let v := run u (T.2.code.take i.val)
          (T.2.code.get i).op.domain v ∧
            ∀ a ∈ (T.2.code.get i).op.inputs v, a.natAbs ≤ H*((2^p)*(2^q)*(n+1))^e := by sorry
