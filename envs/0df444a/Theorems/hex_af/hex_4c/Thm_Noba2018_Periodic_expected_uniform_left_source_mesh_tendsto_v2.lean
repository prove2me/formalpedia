-- Prove2me | Theorems.hex_af.hex_4c.Thm_Noba2018_Periodic_expected_uniform_left_source_mesh_tendsto_v2
-- name    : Noba2018.Periodic.expected_uniform_left_source_mesh_tendsto_v2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:39:13.455845+00:00
-- url     : https://prove2.me/theorems/af4c991f-dd44-5bdf-9c64-ed703a8bc227
-- title:
--   Expected uniform left source mesh tends to the stopped generator
-- statement:
--   Use finite product-window integration and left-time convergence in the actual closed stopped mesh. The statement has no implementation helper declarations in its preamble.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Definitions.hex_ba.hex_e1.Def_Noba2018_Periodic_rightMeshIndex
import Theorems.hex_43.hex_38.Thm_Noba2018_Periodic_right_closed_cell_endpoints_tendsto
import Theorems.hex_26.hex_e2.Thm_Noba2018_Periodic_closed_stopped_source_mesh_integral_tendsto

open MeasureTheory ProbabilityTheory Filter Set Metric ContinuousLinearMap AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Noba2018.Periodic

theorem Noba2018.Periodic.expected_uniform_left_source_mesh_tendsto_v2 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (H : ℝ≥0) (θ : Ω → ℝ≥0) (hθ : Measurable θ)
    (U V : ℝ≥0 → Ω → ℝ) (hU : ∀ t, Measurable (U t))
    (q R : ℝ) (hq : 0 ≤ q) (G : ℝ → ℝ)
    (hG : ContinuousOn G (Icc 0 R)) (hGm : Measurable G)
    (hBand : ∀ ω s, s < θ ω → U s ω ∈ Icc 0 R)
    (hV : ∀ ω t, 0 < t → Tendsto (U · ω) (𝓝[<] t) (𝓝 (V t ω)))
    (u : ℕ → ℕ → ℝ≥0) (Δ : ℕ → ℝ≥0) (K : ℕ → ℕ)
    (hCover : ∀ m t, ∃ i, t ≤ u m i) (hH : ∀ m, u m (K m) = H)
    (hu : ∀ m, StrictMono (u m)) (hu0 : ∀ m, u m 0 = 0)
    (hWidth : ∀ m i, u m (i+1) = u m i+Δ m) (hΔ : Tendsto Δ atTop (𝓝 0)) :
    let μ := ((volume : Measure ℝ).restrict (Ioc 0 (H : ℝ))).map Real.toNNReal
    let F := fun m i ω =>
      if u m i < θ ω then Real.exp (-q*(u m i : ℝ)) * G (U (u m i) ω) else 0
    Tendsto (fun m => ∑ i ∈ Finset.range (K m), (Δ m : ℝ) * (∫ ω, F m i ω ∂P)) atTop
      (𝓝 (∫ p : ℝ≥0×Ω,
        if p.1 ≤ θ p.2 then Real.exp (-q*(p.1 : ℝ))*G (V p.1 p.2) else 0 ∂(μ.prod P))) := by sorry
