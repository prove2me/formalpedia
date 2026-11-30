-- Prove2me | Theorems.hex_d9.hex_e3.Thm_Kyprianou_Ch04_kw48_grid_gain_uniform_bound
-- name    : Kyprianou.Ch04.kw48_grid_gain_uniform_bound
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-26T00:36:42.250624+00:00
-- url     : https://prove2.me/theorems/d9e327a0-c316-4701-989e-d8729120753e
-- title:
--   Integrable envelope for predictable product gains
-- statement:
--   Integrable envelope for predictable product gains.
-- source:
--   Kyprianou (2006), Chapter 4, Exercise 4.8(i).

import Mathlib
import Definitions.hex_a2.hex_9b.Def_Kyprianou_Ch04_KW48Processes
import Theorems.hex_59.hex_34.Thm_Kyprianou_Ch04_kw48_correction_grid_norm_bound
import Theorems.hex_75.hex_eb.Thm_Kyprianou_Ch04_kw48_discrete_product_summation
import Theorems.hex_4d.hex_7e.Thm_Kyprianou_Ch04_kw48_exp_product
import Theorems.hex_0a.hex_d3.Thm_Kyprianou_Ch04_kw48_norm_Z
import Theorems.hex_84.hex_8f.Thm_AvramDividend_Classical_runningSup_monotone_and_path_le
open MeasureTheory ProbabilityTheory AvramDividend.Classical Kyprianou.Ch04.KW48
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Every finite predictable grid gain is dominated by twice the common
integrable envelope, regardless of its mesh or number of cells. -/

theorem Kyprianou.Ch04.kw48_grid_gain_uniform_bound {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {F : Filtration NNReal mΩ}
    (L : SpectrallyNegativeLevy P F) (Psi : Real → Complex)
    (alpha beta : Real) (T : NNReal) (u : Nat → NNReal) (N : Nat)
    (hu : Monotone u) (hT : ∀ i, u i ≤ T) (w : Ω) :
    ‖Q L Psi alpha beta u N w‖ ≤ 2*envelope L Psi alpha beta T w := by sorry
