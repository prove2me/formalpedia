-- Prove2me | Theorems.hex_cf.hex_d1.Thm_Noba2018_Periodic_Bridges_classicalControlledSourceMeshData
-- name    : Noba2018.Periodic.Bridges.classicalControlledSourceMeshData
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:41:23.286712+00:00
-- url     : https://prove2.me/theorems/cfd1034f-0266-56d8-abe3-140b5e93fbca
-- title:
--   ClassicalControlledSourceMeshData
-- statement:
--   Use the funded classical payment convention to control the exact stopped cash and reserve on the bounded mesh.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Theorems.hex_18.hex_94.Thm_AvramDividend_Classical_dividendStrategy_rightLimit_adapted_rightCont
import Theorems.hex_74.hex_9c.Thm_Noba2018_Periodic_Bridges_classicalRightLimitTendstoPrepayment
open MeasureTheory Set Filter Topology AvramDividend.Classical Noba2018.Periodic.Bridges
open scoped NNReal ENNReal BigOperators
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

/-- Actual source states used on active left grid nodes are adapted and
stay in the shifted generator band. The left-limit source state remains
in the same band through the closed terminal time, even at true ruin. -/

theorem Noba2018.Periodic.Bridges.classicalControlledSourceMeshData (X : SpectrallyNegativeLevy P 𝓕) (D : ℝ≥0 → Ω → ℝ)
    (x δ R : ℝ) (hD : IsAdmissible X x D) [𝓕.IsRightContinuous]
    (θ : Ω → ℝ≥0)
    (hθ : ∀ ω, (θ ω : ℝ≥0∞) ≤ ruinTime X x D ω)
    (hR : ∀ ω t, t ≤ θ ω → x + δ + X.X t ω ≤ R) :
    let U := fun t ω => x + δ + X.X t ω - rightLimit D t ω
    let V := fun t ω => x + δ + Function.leftLim (fun s => X.X s ω) t - D t ω
    Adapted 𝓕 U ∧
      (∀ ω s, s < θ ω → U s ω ∈ Icc δ R) ∧
      (∀ ω t, 0 < t → Tendsto (U · ω) (𝓝[<] t) (𝓝 (V t ω))) ∧
      (∀ ω t, 0 < t → t ≤ θ ω → V t ω ∈ Icc δ R) := by sorry
