-- Prove2me | Theorems.hex_5f.hex_13.Thm_Mata2024_Bridges_segmentedMeasureSingularity
-- name    : Mata2024.Bridges.segmentedMeasureSingularity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:24:27.451128+00:00
-- url     : https://prove2.me/theorems/5f13abfe-1ff5-53b8-82a0-8278bb17f3be
-- title:
--   Sum disjoint singular segment pairs
-- statement:
--   Pairwise disjoint support intervals preserve mutual singularity when the regulator measures are summed.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem Mata2024.Bridges.segmentedMeasureSingularity {Ω : Type} [MeasurableSpace Ω] (I : ℕ → Set Ω)
    (hI : ∀ n, MeasurableSet (I n))
    (hD : ∀ n m, n ≠ m → Disjoint (I n) (I m))
    (μ ν : ℕ → Measure Ω)
    (hμ : ∀ n, μ n (I n)ᶜ = 0) (hν : ∀ n, ν n (I n)ᶜ = 0)
    (hS : ∀ n, μ n ⟂ₘ ν n) :
    Measure.sum μ ⟂ₘ Measure.sum ν := by sorry
