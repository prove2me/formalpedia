-- Prove2me | Theorems.hex_d6.hex_e0.Thm_Mata2024_Bridges_rawObservedLeftLimitBefore
-- name    : Mata2024.Bridges.rawObservedLeftLimitBefore
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:35:01.269394+00:00
-- url     : https://prove2.me/theorems/d6e09882-5065-5f74-a73a-71bd6b613180
-- title:
--   Raw Observed Left Limit Before
-- statement:
--   Raw Observed Left Limit Before. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.rawObservedLeftLimitBefore {U : Type} [MeasurableSpace U] (g : ℝ≥0×U → ℝ) (hg : Measurable g) :
    ∃ ℓ : ℝ×U → ℝ, Measurable ℓ ∧
      ∀ (u : U) (B : StieltjesFunction ℝ),
        (∀ t < 0, B t = 0) → ∀ t : ℝ,
        (∀ s : ℝ≥0, (s:ℝ) < t → B s = g (s,u)) → ℓ (t,u) = Function.leftLim B t := by sorry
