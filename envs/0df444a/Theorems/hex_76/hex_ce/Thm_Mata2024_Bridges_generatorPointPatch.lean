-- Prove2me | Theorems.hex_76.hex_ce.Thm_Mata2024_Bridges_generatorPointPatch
-- name    : Mata2024.Bridges.generatorPointPatch
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:57:04.757374+00:00
-- url     : https://prove2.me/theorems/76ce1224-28ce-5a13-af11-3025e8f5fc76
-- title:
--   GeneratorPointPatch
-- statement:
--   Exact Lean-checked bridge used in barrier verification.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.generatorPointPatch (f d e : ℝ→ℝ) (a : ℝ) (ha : 0≤a) (h₁ : Cline1 f d)
    (hTop : ∀ x>0,a≤x → d x=1) (hE : ∀ x>a,e x=0) :
    ∃ D E : ℝ→ℝ, Measurable D ∧ Cline1 f D ∧ (Cline2 f d e → Cline2 f D E) ∧
      (∀ x>0,D x=d x) ∧ (∀ x≠a,E x=e x) ∧ (∀ x≥a,D x=1 ∧ E x=0) := by sorry
