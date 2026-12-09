-- Prove2me | Theorems.hex_d2.hex_51.Thm_Noba2021_Bridges_barrierTimeZeroClip
-- name    : Noba2021.Bridges.barrierTimeZeroClip
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T13:50:22.377048+00:00
-- url     : https://prove2.me/theorems/d251f84d-44c5-5123-ac11-37a497b7054d
-- title:
--   Exact initial cash of double reflection
-- statement:
--   Initial post-payment contact and mutual singularity force projection to the two-barrier interval and the stated initial dividend and injection amounts.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_3a.hex_40.Thm_Noba2021_Bridges_initialRegulatorAtom
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.barrierTimeZeroClip {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) (a x : ℝ) (π : Policy Ω)
    (h : IsBarrier M a x π) :
    ∀ᵐ ω ∂P, π.L 0 ω = max 0 (x-a) ∧ π.R 0 ω = max 0 (-x) := by sorry
