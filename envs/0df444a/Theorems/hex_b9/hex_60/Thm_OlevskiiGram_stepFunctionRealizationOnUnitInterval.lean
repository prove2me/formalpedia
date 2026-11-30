-- Prove2me | Theorems.hex_b9.hex_60.Thm_OlevskiiGram_stepFunctionRealizationOnUnitInterval
-- name    : OlevskiiGram.stepFunctionRealizationOnUnitInterval
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:34:38.028382+00:00
-- url     : https://prove2.me/theorems/b960c0f4-dfe1-426d-a500-e0cb4bb50fd7
-- title:
--   Olevskii Gram: step Function Realization On Unit Interval
-- statement:
--   The same finite realization with the concrete measurability and everywhere
--   pointwise bound needed by the countable compactness construction.  The moment
--   identity is written on `[0,1]`; changing the endpoints does not change a
--   Lebesgue integral.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/StepFunctions.lean#L238-L266
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/StepFunctions.lean#L238-L266

import Definitions.hex_a5.hex_c1.Def_Lean_Code_Definitions
import Definitions.hex_d9.hex_cc.Def_Lean_Code_StepFunctions
set_option autoImplicit true
noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate
open OlevskiiGram

theorem OlevskiiGram.stepFunctionRealizationOnUnitInterval
    {n : Type*}
    {m : ℕ} (_hm : 0 < m)
    (p : Fin m → ℝ) (ζ : Fin m → n → ℂ) :
    (∀ r, 0 ≤ p r) →
    (∑ r, p r = 1) →
    (∀ r j, ‖ζ r j‖ ≤ 1) →
      ∃ f : n → ℝ → ℂ,
        (∀ j, AEStronglyMeasurable (f j)
          (volume.restrict (Set.Icc (0 : ℝ) 1))) ∧
        (∀ j t, ‖f j t‖ ≤ 1) ∧
        ∀ j k,
          (∫ t in Set.Icc (0 : ℝ) (1 : ℝ), f j t * star (f k t)) =
            ∑ r, (p r : ℂ) * ζ r j * star (ζ r k) := by sorry
