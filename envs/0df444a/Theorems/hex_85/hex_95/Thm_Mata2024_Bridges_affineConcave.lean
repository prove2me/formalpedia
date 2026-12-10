-- Prove2me | Theorems.hex_85.hex_95.Thm_Mata2024_Bridges_affineConcave
-- name    : Mata2024.Bridges.affineConcave
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T14:49:30.252825+00:00
-- url     : https://prove2.me/theorems/85958b9a-1bbd-570d-92d4-05f1ccd5d3bf
-- title:
--   Concavity and chord bounds of the capital-injection extension
-- statement:
--   Extending a concave nonnegative-reserve payoff by an affine function with slope beta on the negative half-line preserves global concavity and keeps all chord slopes in [0,beta].
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.affineConcave (f : ℝ → ℝ) (β : ℝ) (hβ : 0 ≤ β) (hf : ConcaveOn ℝ (Ici 0) f)
    (hs : ∀ x ≥ 0, ∀ y ≥ x, 0 ≤ f y-f x ∧ f y-f x ≤ β*(y-x)) :
    let A := fun x : ℝ => if x ≤ 0 then β*x + f 0 else f x
    ConcaveOn ℝ univ A ∧ ∀ x y, x ≤ y → 0 ≤ A y-A x ∧ A y-A x ≤ β*(y-x) := by sorry
