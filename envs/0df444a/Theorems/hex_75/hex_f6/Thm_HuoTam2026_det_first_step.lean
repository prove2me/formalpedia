-- Prove2me | Theorems.hex_75.hex_f6.Thm_HuoTam2026_det_first_step
-- name    : HuoTam2026.det_first_step
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T16:44:33.74964+00:00
-- url     : https://prove2.me/theorems/75f630bd-d427-5ad4-ae68-02a89128974f
-- title:
--   det(I - S) <= det(I - W*W), equality iff V = 0 (open)
-- statement:
--   The first inequality of (2.3): det(I-S) <= det(I-W*W), with equality exactly when V = 0.
-- source:
--   J. Huo and T.-Y. Tam, On the Lin-Zhang Conjecture, arXiv:2612.21393 (2026), Proof of Theorem 2.1

import Definitions.hex_5c.hex_8d.Def_HuoTam2026_Defs
import Mathlib

namespace HuoTam2026

open Matrix
open scoped ComplexOrder

theorem det_first_step {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    (w : Fin m → ℝ) (Z : Fin m → Matrix n n ℂ) (h : WeightedFamily w Z) :
    (det (1 - wSecond w Z)).re ≤ (det (1 - (wMean w Z)ᴴ * wMean w Z)).re ∧
      ((det (1 - wSecond w Z)).re = (det (1 - (wMean w Z)ᴴ * wMean w Z)).re ↔
        variance w Z = 0) := by
  sorry

end HuoTam2026
