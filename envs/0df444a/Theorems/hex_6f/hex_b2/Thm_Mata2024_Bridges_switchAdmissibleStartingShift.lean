-- Prove2me | Theorems.hex_6f.hex_b2.Thm_Mata2024_Bridges_switchAdmissibleStartingShift
-- name    : Mata2024.Bridges.switchAdmissibleStartingShift
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:11:25.125396+00:00
-- url     : https://prove2.me/theorems/6fb2ae8b-a726-5daa-9838-d50cd615cc81
-- title:
--   Transfer admissibility between initial reserves
-- statement:
--   Preserve the reserve path by offsetting extra initial cash with dividends, or missing initial cash with capital injections.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Mata2024.Bridges.switchAdmissibleStartingShift {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E]
    [MeasurableSpace E] (S : SwitchingModel E Ω) (i : E) [IsProbabilityMeasure (S.Pmap i)]
    (x y : ℝ) (hxy : x ≤ y) :
    let δ := y-x
    (∀ π : Policy Ω, switchAdmissible S i x π →
      let ρ : Policy Ω := ⟨fun t ω => π.L t ω+δ,π.R⟩
      switchAdmissible S i y ρ ∧ switchNPV S i ρ.L = switchNPV S i π.L+ENNReal.ofReal δ) ∧
    (∀ π : Policy Ω, switchAdmissible S i y π →
      let ρ : Policy Ω := ⟨π.L,fun t ω => π.R t ω+δ⟩
      switchAdmissible S i x ρ ∧ switchNPV S i ρ.R = switchNPV S i π.R+ENNReal.ofReal δ) := by sorry
