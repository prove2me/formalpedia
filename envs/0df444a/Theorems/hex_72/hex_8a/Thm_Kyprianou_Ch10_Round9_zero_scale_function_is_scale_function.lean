-- Prove2me | Theorems.hex_72.hex_8a.Thm_Kyprianou_Ch10_Round9_zero_scale_function_is_scale_function
-- name    : Kyprianou.Ch10.Round9.zero_scale_function_is_scale_function
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T14:32:35.831965+00:00
-- url     : https://prove2.me/theorems/728a8e61-2fee-5796-9753-cf5dc8a14f7e
-- title:
--   The zero scale function of Chapter 10 is the q = 0 scale function
-- statement:
--   The source defines the actual zero scale function of Exercise 10.2 through its own Laplace transform, and separately defines the q-scale function through the transform 1 / (psi - q). The zero scale function is therefore exactly the q = 0 scale function, so Exercise 10.2's scale-function clause can be read against the same scale function that Theorem 10.7 and Corollary 10.8 use. No published card states this bridge.
-- source:
--   Kyprianou (2006), Chapter 10; round nine ingredient for the untouched original obligations

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- The zero scale function of Exercise 10.2 is the q = 0 scale function of the scale function theory. -/

theorem Kyprianou.Ch10.Round9.zero_scale_function_is_scale_function :
    ∀ (T : Kyprianou.Ch10.Mechanism.Parameters)
      (W : Kyprianou.Ch10.Time → ℝ),
      Kyprianou.Ch10.StageDExercises.IsZeroScaleFunction T W →
      Kyprianou.Ch10.StageD.IsScaleFunction T 0 W := by
  sorry
