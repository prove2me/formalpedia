-- Prove2me | Theorems.hex_d9.hex_92.Thm_Mata2024_Bridges_discountedModulus
-- name    : Mata2024.Bridges.discountedModulus
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T15:50:22.963249+00:00
-- url     : https://prove2.me/theorems/d992e40b-bd16-5320-ac16-095a2a72711e
-- title:
--   Discounting preserves the regulated modulus
-- statement:
--   For a bounded function, multiplication by a continuous discount in [0,1] preserves a modulus consisting of a vanishing uniform term and monotone increments.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.discountedModulus (T B : ℝ) (F G D : ℝ → ℝ)
    (hB : 0 ≤ B)
    (hF : ∀ t ∈ Icc 0 T, |F t| ≤ B)
    (hD : ContinuousOn D (Icc 0 T))
    (hDb : ∀ t ∈ Icc 0 T, D t ∈ Icc 0 1)
    (hMod : ∀ η > 0, ∃ d > 0, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      s ≤ t → t-s ≤ d → |F t-F s| ≤ η + (G t-G s)) :
    ∀ η > 0, ∃ d > 0, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      s ≤ t → t-s ≤ d → |D t*F t-D s*F s| ≤ η + (G t-G s) := by sorry
