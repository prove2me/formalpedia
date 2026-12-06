-- Prove2me | Theorems.hex_79.hex_5c.Thm_Kyprianou_Ch09_convexPositiveDiscountTransformThresholdV1
-- name    : Kyprianou.Ch09.convexPositiveDiscountTransformThresholdV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T19:18:35.093382+00:00
-- url     : https://prove2.me/theorems/795c24da-6453-567c-9d4e-45089b763f10
-- title:
--   Convex positive-discount root gives the transform threshold
-- statement:
--   A convex exponent which is zero at zero lies strictly above a positive level precisely to the right of its nonnegative root at that level.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set
set_option autoImplicit false

/-- A positive root of a convex exponent is exactly the threshold of its
strict upper level set, if the exponent starts at zero. -/

theorem Kyprianou.Ch09.convexPositiveDiscountTransformThresholdV1 (ψ : ℝ → ℝ) (q φ : ℝ)
    (hconv : ConvexOn ℝ (Ici 0) ψ) (hzero : ψ 0 = 0)
    (hq : 0 < q) (hφ0 : 0 ≤ φ) (hroot : ψ φ = q) :
    ∀ β : ℝ, 0 ≤ β → (φ < β ↔ q < ψ β) := by sorry
