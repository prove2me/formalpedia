-- Prove2me | Theorems.hex_c0.hex_ac.Thm_Suzuki2026_hamming_vs_id
-- name    : Suzuki2026.hamming_vs_id
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T20:01:30.314681+00:00
-- url     : https://prove2.me/theorems/c0acc0e0-00bd-5fd9-91e1-26dbf6854f46
-- title:
--   Hamming distance versus identification probability
-- statement:
--   For a nonnegative $T_{xz}$ with rows summing to $1$: $1-p_{\rm id}+\Pr(d_H\ge2)\le\mathbb E[d_H]$, where $p_{\rm id}=N^{-1}\sum_xT_{xx}$.
-- source:
--   T. Suzuki, Exact Rigidity of Optimal (n,n-1) Quantum Random Access Codes, arXiv:2612.05055v1 (2026), Section 3, Eq. (hamming-vs-identification)

import Definitions.hex_bb.hex_21.Def_Suzuki2026_Defs
import Mathlib

namespace Suzuki2026

open Matrix

theorem hamming_vs_id {n : ℕ} (Tm : Bits n → Bits n → ℝ) (hnn : ∀ x z, 0 ≤ Tm x z)
    (hrow : ∀ x, ∑ z, Tm x z = 1) :
    1 - ((2 : ℝ) ^ n)⁻¹ * ∑ x, Tm x x +
        ((2 : ℝ) ^ n)⁻¹ * ∑ x, ∑ z, (if 2 ≤ hamming x z then Tm x z else 0) ≤
      ((2 : ℝ) ^ n)⁻¹ * ∑ x, ∑ z, (hamming x z : ℝ) * Tm x z := by sorry

end Suzuki2026
