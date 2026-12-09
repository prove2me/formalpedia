-- Prove2me | Theorems.hex_ac.hex_33.Thm_Suzuki2026_gram_entries
-- name    : Suzuki2026.gram_entries
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T20:00:32.981872+00:00
-- url     : https://prove2.me/theorems/ac33c966-fa9c-53b8-adf8-f2065754b04b
-- title:
--   Gram entries of the canonical code
-- statement:
--   The Gram matrix of the canonical vectors, $\langle\psi^{\rm can}_x|\psi^{\rm can}_y\rangle=(I+J)_{xy}$, has entries $1$ on the diagonal, $\eta_i(x)/\sqrt n$ at row $x$, column $x\oplus e_i$, and $0$ when $x,y$ differ in at least two bits.
-- source:
--   T. Suzuki, Exact Rigidity of Optimal (n,n-1) Quantum Random Access Codes, arXiv:2612.05055v1 (2026), Section 2.3, canonical Gram entries

import Definitions.hex_bb.hex_21.Def_Suzuki2026_Defs
import Mathlib

namespace Suzuki2026

open Matrix

theorem gram_entries {n : ℕ} (x y : Bits n) :
    (1 + J n) x x = 1 ∧
    (∀ i, (1 + J n) x (flip x i) = eta i x / (Real.sqrt n : ℂ)) ∧
    (2 ≤ hamming x y → (1 + J n) x y = 0) := by sorry

end Suzuki2026
