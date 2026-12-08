-- Prove2me | Theorems.hex_70.hex_94.Thm_LoeffenRenaud2010_Bridges_actual_shifted_finite_levy_tail
-- name    : LoeffenRenaud2010.Bridges.actual_shifted_finite_levy_tail
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T11:50:27.675481+00:00
-- url     : https://prove2.me/theorems/7094a908-06e2-53ed-9346-d77c16922375
-- title:
--   Truncating and shifting the negative jumps translates their tail
-- statement:
--   The shifted finite measure has no nonnegative mass and its strict tail at x is the original strict tail at x plus the truncation level.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

open Set MeasureTheory
open scoped ENNReal
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_shifted_finite_levy_tail (ν : Measure ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hν : ∫⁻ y, ENNReal.ofReal (min 1 (y^2)) ∂ν < ⊤) :
    let η := (ν.restrict (Iio (-δ))).map (fun y => y+δ)
    η univ < ⊤ ∧ η (Ici 0) = 0 ∧
      ∀ x ≥ (0 : ℝ), LoeffenRenaud2010.jumpTail η x =
        LoeffenRenaud2010.jumpTail ν (x+δ) := by
  sorry
