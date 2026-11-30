-- Prove2me | Theorems.hex_a1.hex_f5.Thm_Kyprianou_Ch06_Bridges_nonzeroDriftCountableExceptionalLevelsV2
-- name    : Kyprianou.Ch06.Bridges.nonzeroDriftCountableExceptionalLevelsV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T18:19:47.29425+00:00
-- url     : https://prove2.me/theorems/a1f5a269-135e-5fec-af8f-53b473536e71
-- title:
--   Countably many exceptional times for a nonzero drift and countably many atomic mark laws
-- statement:
--   For each convolution mark law, the exceptional spatial atom levels are countable. With nonzero physical drift, each such level is reached at at most one deterministic time. The union of their inverse affine images is countable and hence Lebesgue-null.
-- source:
--   Kyprianou (2006), Corollary 6.19

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
open MeasureTheory Set Filter
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.nonzeroDriftCountableExceptionalLevelsV2 (A : Nat → Set Real) (hA : ∀ n, (A n).Countable)
    (d x : Real) (hd : d ≠ 0) :
    ∀ᵐ t ∂(volume : Measure Real), ∀ n, x-d*t ∉ A n := by
  sorry
