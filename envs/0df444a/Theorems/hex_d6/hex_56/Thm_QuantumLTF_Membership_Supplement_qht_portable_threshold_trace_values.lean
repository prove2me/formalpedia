-- Prove2me | Theorems.hex_d6.hex_56.Thm_QuantumLTF_Membership_Supplement_qht_portable_threshold_trace_values
-- name    : QuantumLTF.Membership.Supplement.qht_portable_threshold_trace_values
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-08T12:55:35.554072+00:00
-- url     : https://prove2.me/theorems/d6562e82-98a8-5ae5-9608-be5c697dc425
-- title:
--   Exact integer output of the compiled Hermite threshold
-- statement:
--   When run over unbounded integers, the explicit straight-line program compares the coin register to the fixed-point Hermite threshold. The statement covers every supported degree, grid point, and coin value.
-- source:
--   Jain et al., Efficient Quantum Hermite Transform, https://arxiv.org/abs/2510.04929, proof of Lemma 23

import Definitions.hex_25.hex_3d.Def_Section5Verified_HermitePortableTrace
open QAlgorithms QuantumLTF.Example HermiteIntegerEvaluator Section5Verified.HermiteArithmetic HermiteArithmeticTrace

theorem QuantumLTF.Membership.Supplement.qht_portable_threshold_trace_values :
  ∀ (K : ℕ) (γ : ℝ), 0 < γ →
    ∀ q p n r : ℕ, ∀ (hr : 3 ≤ r),
      4 ≤ q → 8 ≤ n → 2 ≤ p → (scale p:ℝ)⁻¹ ≤ 1/100 →
      ∀ k (z : Qubits q) (coins : Qubits p), k+1 ≤ 2^(q-4) →
        let C := constants q p n K γ
        let T := trace r K q p hr C
        let u := initial k z coins
        run u T.2.code T.1 =
          if threshold K q p C k (bitsValue z) ≤ bitsValue coins then 1 else 0 := by sorry
