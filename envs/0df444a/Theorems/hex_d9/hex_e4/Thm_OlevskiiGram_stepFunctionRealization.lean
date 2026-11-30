-- Prove2me | Theorems.hex_d9.hex_e4.Thm_OlevskiiGram_stepFunctionRealization
-- name    : OlevskiiGram.stepFunctionRealization
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:13:59.665539+00:00
-- url     : https://prove2.me/theorems/d9e4876a-c354-5575-9b9c-c86c2cde46f9
-- title:
--   Olevskii Gram: step Function Realization
-- statement:
--   Realize a finite weighted complex Gram decomposition by piecewise constant
--   functions on `(0,1)`.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/StepFunctions.lean#L212-L230
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/StepFunctions.lean#L212-L230

import Definitions.hex_a5.hex_c1.Def_Lean_Code_Definitions
import Definitions.hex_d9.hex_cc.Def_Lean_Code_StepFunctions
set_option autoImplicit true
noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate
open OlevskiiGram

theorem OlevskiiGram.stepFunctionRealization
    {n : Type*}
    {m : ℕ} (_hm : 0 < m)
    (p : Fin m → ℝ) (ζ : Fin m → n → ℂ) :
    (∀ r, 0 ≤ p r) →
    (∑ r, p r = 1) →
    (∀ r j, ‖ζ r j‖ ≤ 1) →
      ∃ f : n → ℝ → ℂ,
        (∀ j, LInfNormLe 1 (f j)) ∧
        ∀ j k,
          (∫ t in Set.Ioo (0 : ℝ) (1 : ℝ), f j t * star (f k t)) =
            ∑ r, (p r : ℂ) * ζ r j * star (ζ r k)
    := by sorry
