-- Prove2me | Theorems.hex_8a.hex_ad.Thm_Noba2018_Periodic_Bridges_positiveDriftScaleExplicit
-- name    : Noba2018.Periodic.Bridges.positiveDriftScaleExplicit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:00:55.217324+00:00
-- url     : https://prove2.me/theorems/8aad90f6-105c-5876-a6ef-b6f53c53668c
-- title:
--   Exact scale for deterministic positive drift
-- statement:
--   For a process with positive deterministic drift and no diffusion or jumps, its nonnegative discount scale is the exponential divided by the drift on the nonnegative half-line, and zero below.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Theorems.hex_fd.hex_bf.Thm_AvramDividend_Classical_continuousOn_Ioi_eq_of_laplace_eq

open MeasureTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.positiveDriftScaleExplicit {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (hc : 0 < L.c) (hσ : L.σ = 0) (hν : L.ν = 0)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction L q W) :
    ∀ x : ℝ, W x = if x < 0 then 0 else Real.exp (q*x/L.c)/L.c := by sorry
