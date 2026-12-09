-- Prove2me | Theorems.hex_94.hex_c5.Thm_Aliev2026_affine_is_ridge_sum
-- name    : Aliev2026.affine_is_ridge_sum
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T08:09:35.378217+00:00
-- url     : https://prove2.me/theorems/94c5485b-8087-5b41-805a-a56fcd38e531
-- title:
--   Affine functions are ridge sums
-- statement:
--   For seven distinct t_k, every affine function c0 + c1 x1 + c2 x2 + c3 x3 is a sum of affine ridge functions along (1, t_k, t_k^2).
-- source:
--   R. A. Aliev, A Counterexample to a Smoothness Problem for Sums of Ridge Functions, arXiv:2612.10456v1 (2026), Section 3

import Definitions.hex_7d.hex_41.Def_Aliev2026_Defs
import Mathlib

namespace Aliev2026

theorem affine_is_ridge_sum (t : Fin 7 → ℝ) (ht : Function.Injective t) (c₀ c₁ c₂ c₃ : ℝ) :
    IsRidgeSum t (fun g => ∃ β γ : ℝ, ∀ u, g u = β * u + γ)
      (fun x => c₀ + c₁ * x 0 + c₂ * x 1 + c₃ * x 2) := by sorry

end Aliev2026
