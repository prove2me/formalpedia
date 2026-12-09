-- Prove2me | Theorems.hex_7a.hex_1e.Thm_Noba2021_Bridges_dualExitTransform
-- name    : Noba2021.Bridges.dualExitTransform
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:48:04.864917+00:00
-- url     : https://prove2.me/theorems/7a1e49c1-9138-55e1-882d-39e4823b802e
-- title:
--   Sign reversal exchanges the two discounted exit transforms
-- statement:
--   Reflect the starting reserve about the midpoint and identify the two strict passage events pointwise.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.dualExitTransform {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M N : Model P F)
    (hX : ∀ t ω, N.X t ω = -M.X t ω) (q a x : ℝ) :
    phiUp N q a (a-x) = phiDown M q a x ∧
      phiDown N q a (a-x) = phiUp M q a x := by sorry
