-- Prove2me | Theorems.hex_d5.hex_26.Thm_Mata2024_Bridges_startingReserveGapAtExpClock
-- name    : Mata2024.Bridges.startingReserveGapAtExpClock
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:49:28.530645+00:00
-- url     : https://prove2.me/theorems/d526b33b-3ec6-55ef-9e40-5cb9941af411
-- title:
--   StartingReserveGapAtExpClock
-- statement:
--   At an independent exponential observation, the normalized starting-reserve gap converges in L¹ to the pre-exit indicator.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
set_option autoImplicit false
noncomputable section

theorem Mata2024.Bridges.startingReserveGapAtExpClock {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (q b x : ℝ) (hq : 0<q) (hx : x∈Ioo 0 b)
    (Z : ℝ→Ω×ℝ→ℝ) (hmZ : ∀ y,Measurable (Z y))
    (hZ : ∀ y, ∀ᵐ ω ∂P, ∀ t,Z y (ω,t)=reserve M y (barrier M b y) t.toNNReal ω)
    (u v : ℝ→ℝ) (hu : ContinuousAt u 0) (hv : ContinuousAt v 0)
    (hu0 : u 0=x) (hv0 : v 0=x)
    (hwin : ∀ᶠ ε : ℝ in 𝓝[>]0, 0≤u ε ∧ u ε≤x ∧ x≤v ε ∧ v ε≤b ∧ v ε=u ε+ε) :
    let μ := P.prod (expMeasure q)
    let T (ω : Ω) : ℝ≥0∞ := min (firstAbove (fun t w => x+M.X t w) b ω)
      (firstBelow (fun t w => x+M.X t w) 0 ω)
    let m (z : Ω×ℝ) := if (z.2.toNNReal:ℝ≥0∞)<T z.1 then (1:ℝ) else 0
    let d (ε : ℝ) (z : Ω×ℝ) := (Z (v ε) z-Z (u ε) z)/ε
    Measurable m ∧ (∀ z,m z=0 ∨ m z=1) ∧
      (∀ᶠ ε : ℝ in 𝓝[>]0,∀ᵐ z ∂μ,d ε z∈Icc (0:ℝ) 1) ∧
      Tendsto (fun ε : ℝ => ∫ z,|d ε z-m z| ∂μ) (𝓝[>]0) (𝓝 0) := by sorry
