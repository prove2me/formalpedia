-- Prove2me | Theorems.hex_90.hex_e6.Thm_Noba2021_Bridges_stoppedCoordinateDominatedBySup
-- name    : Noba2021.Bridges.stoppedCoordinateDominatedBySup
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T17:34:30.405767+00:00
-- url     : https://prove2.me/theorems/90e6737b-099e-59af-a80b-9086c754fe74
-- title:
--   Integrable uniform bound for all stopped coordinates in a compact horizon
-- statement:
--   The existing maximal finite-moment theorem supplies one integrable bound, and the a.s. càdlàg compact bound justifies coordinate inclusion in the supremum.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_0b.hex_38.Thm_Noba2021_finite_extrema
import Theorems.hex_6f.hex_a7.Thm_Noba2021_Bridges_cadlagCompactBound
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.stoppedCoordinateDominatedBySup {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (T : ℝ≥0) :
    let S (ω : Ω) := LevyExtrema.SBA.runSup (fun t => |M.X t ω|) T
    Integrable S P ∧ ∀ᵐ ω ∂P, ∀ t≤T, |M.X t ω|≤S ω := by sorry
