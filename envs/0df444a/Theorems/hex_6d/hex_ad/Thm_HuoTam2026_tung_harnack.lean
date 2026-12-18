-- Prove2me | Theorems.hex_6d.hex_ad.Thm_HuoTam2026_tung_harnack
-- name    : HuoTam2026.tung_harnack
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T16:44:57.841415+00:00
-- url     : https://prove2.me/theorems/6dadeceb-d8fb-55ed-9655-2d3d0db6638d
-- title:
--   Tung's Harnack inequality with both equality cases (open)
-- statement:
--   For a strict contraction X: e^{-Phi(X)} <= det(I-X*X)/|det(I-X)|^2 <= e^{Phi(X)}; upper equality iff X >= 0, lower equality iff X <= 0.
-- source:
--   J. Huo and T.-Y. Tam, On the Lin-Zhang Conjecture, arXiv:2612.21393 (2026), Equation (1.1), proofs of Theorem 2.1 and Corollary 3.3

import Definitions.hex_5c.hex_8d.Def_HuoTam2026_Defs
import Mathlib

namespace HuoTam2026

open Matrix
open scoped ComplexOrder

theorem tung_harnack {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℂ) (hX : IsStrictContraction X) :
    Real.exp (-Phi X) ≤ harnackQuot X ∧ harnackQuot X ≤ Real.exp (Phi X) ∧
      (harnackQuot X = Real.exp (Phi X) ↔ X.PosSemidef) ∧
      (harnackQuot X = Real.exp (-Phi X) ↔ (-X).PosSemidef) := by
  sorry

end HuoTam2026
