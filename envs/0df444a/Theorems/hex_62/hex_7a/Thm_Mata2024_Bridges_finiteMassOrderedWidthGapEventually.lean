-- Prove2me | Theorems.hex_62.hex_7a.Thm_Mata2024_Bridges_finiteMassOrderedWidthGapEventually
-- name    : Mata2024.Bridges.finiteMassOrderedWidthGapEventually
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:42:16.943474+00:00
-- url     : https://prove2.me/theorems/627ae377-f1b4-5eaa-b69a-f2ab10653be9
-- title:
--   FiniteMassOrderedWidthGapEventually
-- statement:
--   Exact checked support for the starting-reserve derivative in Lemma 3.3.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem Mata2024.Bridges.finiteMassOrderedWidthGapEventually {A : Type} [MeasurableSpace A] (μ : Measure A) [IsFiniteMeasure μ]
    (m : A→ℝ) (d l u : ℝ→A→ℝ)
    (hm : Measurable m) (hm0 : ∀ a, m a ∈ Icc (0:ℝ) 1)
    (hd : ∀ ε > 0, Measurable (d ε))
    (hl : ∀ ε > 0, Measurable (l ε))
    (hu : ∀ ε > 0, Measurable (u ε))
    (hB : ∀ᶠ ε : ℝ in 𝓝[>]0, ∀ᵐ a ∂μ, 0≤l ε a ∧ u ε a≤1 ∧
        l ε a ≤ m a ∧ m a≤u ε a ∧ l ε a≤d ε a ∧ d ε a≤u ε a)
    (h : Tendsto (fun ε : ℝ => ∫ a,u ε a-l ε a ∂μ) (𝓝[>]0) (𝓝 0)) :
    Tendsto (fun ε : ℝ => ∫ a,|d ε a-m a| ∂μ) (𝓝[>]0) (𝓝 0) := by sorry
