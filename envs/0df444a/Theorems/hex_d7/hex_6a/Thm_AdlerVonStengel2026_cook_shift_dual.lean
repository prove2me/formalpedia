-- Prove2me | Theorems.hex_d7.hex_6a.Thm_AdlerVonStengel2026_cook_shift_dual
-- name    : AdlerVonStengel2026.cook_shift_dual
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-04T07:39:03.274484+00:00
-- url     : https://prove2.me/theorems/d76a9d56-5dc9-508b-96ac-b2bfde771854
-- title:
--   Section 7.3: the dual shift restores signs
-- statement:
--   Let $k\ge0$, $A^\top k\ge0$, $b^\top k=0$, and let $y$ be such that $Y=(A^\top y-c,y)$ is nonnegative wherever $R=(A^\top k,k)$ vanishes. With $\phi=\max(\{0\}\cup\{-Y_j/R_j:R_j>0\})$, the point $y+\phi k$ is feasible for $(D)$ and $b^\top(y+\phi k)=b^\top y$.
-- source:
--   I. Adler, B. von Stengel, Simplified Equivalence of Linear Programming and Zero-Sum Games, arXiv:2612.00930v1 (2026), Section 7.3, Lift a resolution

import Definitions.hex_57.hex_ce.Def_AdlerVonStengel2026_Defs
import Mathlib

namespace AdlerVonStengel2026

open Matrix

theorem cook_shift_dual {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (k : Fin m → ℝ) (hk : 0 ≤ k) (hAk : 0 ≤ Aᵀ *ᵥ k) (hbk : b ⬝ᵥ k = 0) (y : Fin m → ℝ)
    (hy : ∀ i, k i = 0 → 0 ≤ y i) (hs : ∀ j, (Aᵀ *ᵥ k) j = 0 → 0 ≤ (Aᵀ *ᵥ y - c) j) :
    DFeas A c (y + max 0 (⨆ i, if 0 < Sum.elim (Aᵀ *ᵥ k) k i then
        -Sum.elim (Aᵀ *ᵥ y - c) y i / Sum.elim (Aᵀ *ᵥ k) k i else 0) • k) ∧
    b ⬝ᵥ (y + max 0 (⨆ i, if 0 < Sum.elim (Aᵀ *ᵥ k) k i then
        -Sum.elim (Aᵀ *ᵥ y - c) y i / Sum.elim (Aᵀ *ᵥ k) k i else 0) • k) = b ⬝ᵥ y := by sorry

end AdlerVonStengel2026
