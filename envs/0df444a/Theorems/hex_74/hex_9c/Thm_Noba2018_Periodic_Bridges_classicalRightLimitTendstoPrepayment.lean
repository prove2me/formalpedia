-- Prove2me | Theorems.hex_74.hex_9c.Thm_Noba2018_Periodic_Bridges_classicalRightLimitTendstoPrepayment
-- name    : Noba2018.Periodic.Bridges.classicalRightLimitTendstoPrepayment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:56:23.643802+00:00
-- url     : https://prove2.me/theorems/749c68db-33d9-5a57-b58f-69d774ceaec3
-- title:
--   ClassicalRightLimitTendstoPrepayment
-- statement:
--   Control the actual funded dividend strategy on bounded stopped intervals, keeping the correct left payment at ruin.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open MeasureTheory Set Filter Topology AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ}

private theorem at_le_rightLimit
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (ω : Ω) (s : ℝ≥0) : D s ω ≤ rightLimit D s ω := by
  letI : Nonempty (Ioi s) := ⟨⟨s + 1, by simp⟩⟩
  unfold rightLimit
  exact le_ciInf (fun u => hD.2.1 ω u.property.le)

private theorem rightLimit_le_later
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (ω : Ω) {s t : ℝ≥0} (hst : s < t) :
    rightLimit D s ω ≤ D t ω := by
  unfold rightLimit
  exact ciInf_le ⟨D s ω, by
    rintro _ ⟨u, rfl⟩
    exact hD.2.1 ω u.property.le⟩ (⟨t, hst⟩ : Ioi s)

theorem Noba2018.Periodic.Bridges.classicalRightLimitTendstoPrepayment (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (ω : Ω) (t : ℝ≥0) :
    Tendsto (fun s : ℝ≥0 => rightLimit D s ω) (𝓝[<] t) (𝓝 (D t ω)) := by sorry
