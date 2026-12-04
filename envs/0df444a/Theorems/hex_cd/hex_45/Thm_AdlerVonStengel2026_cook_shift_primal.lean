-- Prove2me | Theorems.hex_cd.hex_45.Thm_AdlerVonStengel2026_cook_shift_primal
-- name    : AdlerVonStengel2026.cook_shift_primal
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-04T07:38:52.350472+00:00
-- url     : https://prove2.me/theorems/cd451885-971d-5edd-a235-05e6eacd6777
-- title:
--   Section 7.3: the primal shift restores signs
-- statement:
--   Let $h\ge0$, $Ah\le0$, $c^\top h=0$, and let $x$ be such that $X=(x,b-Ax)$ is nonnegative wherever $H=(h,-Ah)$ vanishes. With $\theta=\max(\{0\}\cup\{-X_i/H_i:H_i>0\})$, the point $x+\theta h$ is feasible for $(P)$ and $c^\top(x+\theta h)=c^\top x$.
-- source:
--   I. Adler, B. von Stengel, Simplified Equivalence of Linear Programming and Zero-Sum Games, arXiv:2612.00930v1 (2026), Section 7.3, Lift a resolution

import Definitions.hex_57.hex_ce.Def_AdlerVonStengel2026_Defs
import Mathlib

namespace AdlerVonStengel2026

open Matrix

theorem cook_shift_primal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (h : Fin n → ℝ) (hh : 0 ≤ h) (hAh : A *ᵥ h ≤ 0) (hch : c ⬝ᵥ h = 0) (x : Fin n → ℝ)
    (hx : ∀ j, h j = 0 → 0 ≤ x j) (hs : ∀ i, (A *ᵥ h) i = 0 → 0 ≤ (b - A *ᵥ x) i) :
    PFeas A b (x + max 0 (⨆ i, if 0 < Sum.elim h (-(A *ᵥ h)) i then
        -Sum.elim x (b - A *ᵥ x) i / Sum.elim h (-(A *ᵥ h)) i else 0) • h) ∧
    c ⬝ᵥ (x + max 0 (⨆ i, if 0 < Sum.elim h (-(A *ᵥ h)) i then
        -Sum.elim x (b - A *ᵥ x) i / Sum.elim h (-(A *ᵥ h)) i else 0) • h) = c ⬝ᵥ x := by sorry

end AdlerVonStengel2026
