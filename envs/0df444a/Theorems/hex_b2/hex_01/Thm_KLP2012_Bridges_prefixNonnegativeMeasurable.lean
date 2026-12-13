-- Prove2me | Theorems.hex_b2.hex_01.Thm_KLP2012_Bridges_prefixNonnegativeMeasurable
-- name    : KLP2012.Bridges.prefixNonnegativeMeasurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T17:51:08.063404+00:00
-- url     : https://prove2.me/theorems/b2016a73-958c-510e-be33-27227e9248e8
-- title:
--   Finite-time nonnegative reserve is observable at its endpoint
-- statement:
--   For right-continuous paths, countably many rational reserves strictly before s and the endpoint determine nonnegativity throughout.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem KLP2012.Bridges.prefixNonnegativeMeasurable {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
    (U : ℝ≥0 → Ω → ℝ) (hUm : Adapted 𝓕 U)
    (hU : ∀ ω t, ContinuousWithinAt (fun u=>U u ω) (Ici t) t) (s : ℝ≥0) (hs : 0<s) :
    MeasurableSet[𝓕 s] {ω | ∀ u : ℝ≥0, 0 < u → u ≤ s → 0 ≤ U u ω}  := by sorry
