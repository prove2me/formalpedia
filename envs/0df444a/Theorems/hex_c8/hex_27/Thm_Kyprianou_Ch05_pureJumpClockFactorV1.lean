-- Prove2me | Theorems.hex_c8.hex_27.Thm_Kyprianou_Ch05_pureJumpClockFactorV1
-- name    : Kyprianou.Ch05.pureJumpClockFactorV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T17:36:12.722131+00:00
-- url     : https://prove2.me/theorems/c8273598-11ba-438b-898b-847a1af94686
-- title:
--   Lipschitz factorisation through an increasing variation clock
-- statement:
--   The increment bound makes the signed path a well-defined 1-Lipschitz function on the variation-clock image; use the proved McShane extension.
-- source:
--   Kyprianou (2006), Exercise 5.9; Bretagnolle (1971); deterministic supporting lemmas.

import Mathlib
import Theorems.hex_74.hex_60.Thm_FamousTheorems_mcshane_lipschitz_extension
open MeasureTheory ProbabilityTheory Filter Set Function Topology
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch05.pureJumpClockFactorV1
    (f V : ℝ≥0 → ℝ) (T : ℝ≥0)
    (h : ∀ u ∈ Icc 0 T, ∀ v ∈ Icc 0 T,
      |f u - f v| ≤ |V u - V v|) :
    ∃ g : ℝ → ℝ, LipschitzWith 1 g ∧
      ∀ t ∈ Icc 0 T, g (V t) = f t := by sorry
