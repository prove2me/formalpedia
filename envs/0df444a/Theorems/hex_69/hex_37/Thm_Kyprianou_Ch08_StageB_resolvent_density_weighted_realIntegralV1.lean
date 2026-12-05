-- Prove2me | Theorems.hex_69.hex_37.Thm_Kyprianou_Ch08_StageB_resolvent_density_weighted_realIntegralV1
-- name    : Kyprianou.Ch08.StageB.resolvent_density_weighted_realIntegralV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:16:31.12522+00:00
-- url     : https://prove2.me/theorems/69374319-cbc7-58ac-b396-9f2c5c934659
-- title:
--   Integrate an arbitrary bounded nonnegative mark against a real resolvent density
-- statement:
--   Integrate an arbitrary bounded nonnegative mark against a real resolvent density.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open MeasureTheory Set Filter Topology ProbabilityTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.resolvent_density_weighted_realIntegralV1 (U : Measure ℝ) (u : ℝ → ℝ) (g : ℝ → ℝ≥0∞)
    (hu : Measurable u) (hun : ∀ x, 0 ≤ u x)
    (hg : Measurable g) (hgfin : ∀ x, g x ≠ ⊤)
    (hgs : ∀ x < 0, g x = 0)
    (hU : U = volume.withDensity (fun x => ENNReal.ofReal (u x))) :
    (∫⁻ x, g x ∂U).toReal = ∫ x in Ici (0 : ℝ), u x * (g x).toReal ∂volume := by sorry
