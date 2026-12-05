-- Prove2me | Theorems.hex_65.hex_31.Thm_Kyprianou_Ch08_StageB_weightedGeometricDensityBoundV1
-- name    : Kyprianou.Ch08.StageB.weightedGeometricDensityBoundV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:36:02.739278+00:00
-- url     : https://prove2.me/theorems/65315f8e-1d44-5d60-9bed-abcefe019e3a
-- title:
--   Pointwise weighted bound on a geometric density sum
-- statement:
--   A geometric bound on each nonnegative convolution density implies a uniform bound on the summed density multiplied by its argument.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

open Filter Set
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.weightedGeometricDensityBoundV1 (R : ℝ → ℝ) (F : ℕ → ℝ → ℝ) (r : ℝ)
    (hr₀ : 0 ≤ r) (hr₁ : r < 1) (hRz : ∀ x ≤ 0, R x = 0)
    (hFn : ∀ n x, 0 < x → 0 ≤ F n x)
    (hFbd : ∀ n x, 0 < x → F n x ≤ ((n+1 : ℝ)^2 * r^(n+1)) / x)
    (hR : ∀ x > 0, R x = ∑' n, F n x) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |x * R x| ≤ M := by sorry
