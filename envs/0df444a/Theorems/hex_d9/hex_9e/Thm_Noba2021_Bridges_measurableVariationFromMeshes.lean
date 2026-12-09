-- Prove2me | Theorems.hex_d9.hex_9e.Thm_Noba2021_Bridges_measurableVariationFromMeshes
-- name    : Noba2021.Bridges.measurableVariationFromMeshes
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T13:34:07.95425+00:00
-- url     : https://prove2.me/theorems/d99e87bb-ba30-5bf9-9c51-aa9e36cfc19e
-- title:
--   Measurability of variation from finite past meshes
-- statement:
--   Monotone finite meshes converging pointwise through the path give a countable variation supremum and hence measurable cumulative variation.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
set_option autoImplicit false

theorem Noba2021.Bridges.measurableVariationFromMeshes {Ω : Type} [MeasurableSpace Ω] (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (Q : ℕ → ℝ≥0 → ℝ≥0) (u : ℕ → ℕ → ℝ≥0) (N : ℕ → ℕ)
    (hQ : ∀ k, Monotone (Q k))
    (hmap : ∀ k, MapsTo (Q k) (Icc 0 T) (Icc 0 T))
    (hu : ∀ k, Monotone (u k))
    (himage : ∀ k, Q k '' Icc 0 T = u k '' Iic (N k))
    (hlim : ∀ ω s, s ∈ Icc 0 T → Tendsto (fun k => X (Q k s) ω) atTop (𝓝 (X s ω)))
    (hm : ∀ s ≤ T, Measurable (X s)) :
    Measurable (fun ω => eVariationOn (fun s => X s ω) (Icc 0 T)) := by sorry
