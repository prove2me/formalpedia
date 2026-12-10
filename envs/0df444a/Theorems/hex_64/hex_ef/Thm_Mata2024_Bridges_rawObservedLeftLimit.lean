-- Prove2me | Theorems.hex_64.hex_ef.Thm_Mata2024_Bridges_rawObservedLeftLimit
-- name    : Mata2024.Bridges.rawObservedLeftLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T17:30:36.385665+00:00
-- url     : https://prove2.me/theorems/64efa692-f8ff-5659-8087-586a771aee6d
-- title:
--   Raw measurable left-limit function of observed paths
-- statement:
--   Raw measurable left-limit function of observed paths. The statement preserves the exact path and measurability assumptions of the clock reduction.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.rawObservedLeftLimit {U : Type} [MeasurableSpace U] (g : ℝ≥0×U → ℝ) (hg : Measurable g) :
    ∃ ℓ : ℝ×U → ℝ, Measurable ℓ ∧
      ∀ (u : U) (B : StieltjesFunction ℝ),
        (∀ t : ℝ≥0, B t = g (t,u)) → (∀ t < 0, B t = 0) →
        ∀ t : ℝ, ℓ (t,u) = Function.leftLim B t := by sorry
