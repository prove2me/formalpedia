-- Prove2me | Theorems.hex_68.hex_fe.Thm_Mata2024_Bridges_switchAdaptedCadlagModification
-- name    : Mata2024.Bridges.switchAdaptedCadlagModification
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:10:53.027894+00:00
-- url     : https://prove2.me/theorems/68fee065-d003-5efc-962d-2fe1944b094f
-- title:
--   Adapted right-continuous version of the MAP driver
-- statement:
--   Remove a null exceptional set in the completed natural filtration and get an everywhere càdlàg adapted modification.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Mata2024.Bridges.switchAdaptedCadlagModification {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E]
    [MeasurableSpace E] (S : SwitchingModel E Ω) (hS : IsMAP S) (i : E) :
    ∃ Z : ℝ≥0 → Ω → ℝ, Adapted (S.Fmap i) Z ∧ Z 0 = (fun _ => 0) ∧
      (∀ ω, IsCadlag (fun t => Z t ω)) ∧ (∀ᵐ ω ∂S.Pmap i, ∀ t, Z t ω = S.X t ω) := by sorry
