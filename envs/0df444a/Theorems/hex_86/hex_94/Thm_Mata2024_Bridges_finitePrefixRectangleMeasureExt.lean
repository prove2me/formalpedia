-- Prove2me | Theorems.hex_86.hex_94.Thm_Mata2024_Bridges_finitePrefixRectangleMeasureExt
-- name    : Mata2024.Bridges.finitePrefixRectangleMeasureExt
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:29:27.828794+00:00
-- url     : https://prove2.me/theorems/86942330-f0a3-57e7-99e7-942b10f5511c
-- title:
--   Finite Prefix Rectangle Measure Ext
-- statement:
--   Finite Prefix Rectangle Measure Ext. Exact supporting result for the fixed-barrier regime-switching restart and discounted continuation.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false

theorem Mata2024.Bridges.finitePrefixRectangleMeasureExt {A B C : Type} [mA : MeasurableSpace A] [mB : MeasurableSpace B] [mC : MeasurableSpace C]
    (μ ν : Measure (A × (ℕ → B×C))) [IsFiniteMeasure μ]
    (h : ∀ (T : Set A) (n : ℕ) (D : ℕ → Set B) (F : ℕ → Set C),
      MeasurableSet T → (∀ k < n, MeasurableSet (D k)) → (∀ k < n, MeasurableSet (F k)) →
      μ (T ×ˢ {z | ∀ k < n, (z k).1 ∈ D k ∧ (z k).2 ∈ F k}) =
        ν (T ×ˢ {z | ∀ k < n, (z k).1 ∈ D k ∧ (z k).2 ∈ F k})) : μ = ν := by sorry
