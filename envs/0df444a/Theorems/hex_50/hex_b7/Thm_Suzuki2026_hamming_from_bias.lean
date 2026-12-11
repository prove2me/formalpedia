-- Prove2me | Theorems.hex_50.hex_b7.Thm_Suzuki2026_hamming_from_bias
-- name    : Suzuki2026.hamming_from_bias
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T20:01:17.634906+00:00
-- url     : https://prove2.me/theorems/50b79345-66ff-56b7-af39-a3dad8ecca90
-- title:
--   Mean Hamming distance from the bit biases
-- statement:
--   For any matrix $T_{xz}$ whose rows sum to $1$: $N^{-1}\sum_{x,z}d_H(x,z)T_{xz}=\frac n2\bigl(1-\frac1n\sum_ib_i\bigr)$ with $b_i=N^{-1}\sum_{x,z}(\pm1)T_{xz}$, the sign $+1$ when $x_i=z_i$.
-- source:
--   T. Suzuki, Exact Rigidity of Optimal (n,n-1) Quantum Random Access Codes, arXiv:2612.05055v1 (2026), Section 3, Eq. (hamming-from-pgm-bias)

import Definitions.hex_bb.hex_21.Def_Suzuki2026_Defs
import Mathlib

namespace Suzuki2026

open Matrix

theorem hamming_from_bias {n : ℕ} (Tm : Bits n → Bits n → ℝ) (hrow : ∀ x, ∑ z, Tm x z = 1) :
    ((2 : ℝ) ^ n)⁻¹ * ∑ x, ∑ z, (hamming x z : ℝ) * Tm x z =
      (n : ℝ) / 2 * (1 - (n : ℝ)⁻¹ * ∑ i, ((2 : ℝ) ^ n)⁻¹ *
        ∑ x, ∑ z, (if x i = z i then 1 else -1) * Tm x z) := by sorry

end Suzuki2026
