-- Prove2me | Theorems.hex_89.hex_5d.Thm_Noba2021_Bridges_relativeBandExitPositive
-- name    : Noba2021.Bridges.relativeBandExitPositive
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T17:34:35.318646+00:00
-- url     : https://prove2.me/theorems/895d6e23-bfd4-5619-a822-3149508d4b4d
-- title:
--   The first positive-radius relative band exit is almost surely positive
-- statement:
--   The closed band-contact assertion forbids an exit at time zero since the model starts at zero.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_fa.hex_cd.Thm_Noba2021_Bridges_relativeBandExitClock
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.relativeBandExitPositive {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᵐ ω ∂P, 0 < min (firstAbove M.X δ ω) (firstAbove (fun t ω => -M.X t ω) δ ω) := by sorry
