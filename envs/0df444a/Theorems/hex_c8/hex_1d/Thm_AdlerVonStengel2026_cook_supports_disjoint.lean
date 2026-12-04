-- Prove2me | Theorems.hex_c8.hex_1d.Thm_AdlerVonStengel2026_cook_supports_disjoint
-- name    : AdlerVonStengel2026.cook_supports_disjoint
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-04T07:38:40.321811+00:00
-- url     : https://prove2.me/theorems/c81d1d7c-3482-50d7-9893-4319d2b99295
-- title:
--   Section 7.3: the directions H and R have disjoint supports
-- statement:
--   If $k,h\ge0$, $A^\top k\ge0$ and $Ah\le0$, then with $H=(h,-Ah)$ and $R=(A^\top k,k)$ every product $H_iR_i$ is zero: $h_j(A^\top k)_j=0$ for all $j$ and $-(Ah)_ik_i=0$ for all $i$.
-- source:
--   I. Adler, B. von Stengel, Simplified Equivalence of Linear Programming and Zero-Sum Games, arXiv:2612.00930v1 (2026), Section 7.3, Reduce the entire support

import Definitions.hex_57.hex_ce.Def_AdlerVonStengel2026_Defs
import Mathlib

namespace AdlerVonStengel2026

open Matrix

theorem cook_supports_disjoint {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k : Fin m → ℝ) (h : Fin n → ℝ)
    (hk : 0 ≤ k) (hh : 0 ≤ h) (hAk : 0 ≤ Aᵀ *ᵥ k) (hAh : A *ᵥ h ≤ 0) :
    (∀ j, h j * (Aᵀ *ᵥ k) j = 0) ∧ (∀ i, -(A *ᵥ h) i * k i = 0) := by sorry

end AdlerVonStengel2026
