-- Prove2me | Theorems.hex_7e.hex_06.Thm_Noba2018_Periodic_observation_measurability
-- name    : Noba2018.Periodic.observation_measurability
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:48:02.401726+00:00
-- url     : https://prove2.me/theorems/7e060467-681a-540a-a178-d6e46f7afa37
-- title:
--   Support: observation stopping times and joint measurability
-- statement:
--   The adapted right-continuous risk process is jointly measurable. Every observation time is a stopping time in the joint filtration, and the risk process evaluated at each observation is measurable.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), Insurance: Mathematics and Economics 80, 29–44; Sections 2.1–2.2, supporting construction.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

namespace Noba2018.Periodic

theorem observation_measurability {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (r : ℝ) (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T) :
    Measurable (Function.uncurry L.X) ∧
    (∀ n : ℕ, ∀ t : ℝ≥0, MeasurableSet[𝓕 t] {ω | T n ω ≤ t}) ∧
    (∀ n : ℕ, Measurable (fun ω => L.X (T n ω) ω)) := by
  sorry

end Noba2018.Periodic
