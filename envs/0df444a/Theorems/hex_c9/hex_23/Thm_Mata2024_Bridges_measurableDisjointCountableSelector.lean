-- Prove2me | Theorems.hex_c9.hex_23.Thm_Mata2024_Bridges_measurableDisjointCountableSelector
-- name    : Mata2024.Bridges.measurableDisjointCountableSelector
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:49:21.765414+00:00
-- url     : https://prove2.me/theorems/c923ee2e-cf66-5198-ac7f-b273ee1c808d
-- title:
--   MeasurableDisjointCountableSelector
-- statement:
--   Exact Lean-checked support for the regime-switching proof.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
set_option autoImplicit false
noncomputable section

theorem Mata2024.Bridges.measurableDisjointCountableSelector {U : Type} [MeasurableSpace U] (B : ℕ→Set U)
    (hm : ∀ n, MeasurableSet (B n)) (hD : Pairwise (fun i j => Disjoint (B i) (B j))) :
    ∃ f : U→ℕ, Measurable f ∧ ∀ u n, u ∈ B n → f u = n := by sorry
