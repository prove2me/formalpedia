-- Prove2me | Theorems.hex_ca.hex_1c.Thm_AdlerVonStengel2026_tucker_skew
-- name    : AdlerVonStengel2026.tucker_skew
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-04T07:26:25.514427+00:00
-- url     : https://prove2.me/theorems/ca1c6cf0-f17e-5f4e-be1e-c85e9a63c924
-- title:
--   Tucker's theorem for skew-symmetric matrices
-- statement:
--   For every real skew-symmetric matrix $K$ ($K^\top=-K$) on a nonempty finite index set there is a probability vector $a$ with $Ka\le0$ and $a-Ka>0$ componentwise.
-- source:
--   I. Adler, B. von Stengel, Simplified Equivalence of Linear Programming and Zero-Sum Games, arXiv:2612.00930v1 (2026), Section 5, Remark 2 (Tucker 1956, Theorem 7)

import Definitions.hex_57.hex_ce.Def_AdlerVonStengel2026_Defs
import Mathlib

namespace AdlerVonStengel2026

open Matrix

theorem tucker_skew {ι : Type*} [Fintype ι] [Nonempty ι] (K : Matrix ι ι ℝ) (hK : Kᵀ = -K) :
    ∃ a : ι → ℝ, IsStrategy a ∧ K *ᵥ a ≤ 0 ∧ ∀ i, 0 < a i - (K *ᵥ a) i := by sorry

end AdlerVonStengel2026
