-- Prove2me | Theorems.hex_c2.hex_7e.Thm_SchwartzMap_UnitAddTorus_coordinate_torus_projection_measure_preserving
-- name    : SchwartzMap.UnitAddTorus.coordinate_torus_projection_measure_preserving
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:57:03.954123+00:00
-- url     : https://prove2.me/theorems/c27e1ae7-4645-4585-a084-60864d0e4f1f
-- title:
--   SchwartzMap.UnitAddTorus.coordinate_torus_projection_measure_preserving
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | SpherePacking | external Lean 4.33.1 validation; bundle SHA256 ecca43e9570778e44777003bd5984d4ec94cd395fce5324c69b88ac50ad79ed2

import Mathlib
import Definitions.hex_6a.hex_34.Def_SpherePacking
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
open scoped BigOperators Real
open MeasureTheory
open SchwartzMap SchwartzMap.UnitAddTorus

theorem SchwartzMap.UnitAddTorus.coordinate_torus_projection_measure_preserving (n : ℕ) (t : ℝ) :
    MeasurePreserving (coordinateTorusProjection n)
      (Measure.pi fun _ : Fin n => (volume : Measure ℝ).restrict (Set.Ioc t (t + 1)))
      (volume : Measure (UnitAddTorus (Fin n))) := by sorry
