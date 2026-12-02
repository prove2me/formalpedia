-- Prove2me | Theorems.hex_66.hex_a7.Thm_DeGiorgi_solution_aestronglyMeasurable_on
-- name    : DeGiorgi.solution_aestronglyMeasurable_on
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:52:17.025027+00:00
-- url     : https://prove2.me/theorems/66a73b9d-3b25-57e7-a16a-c3d343d6374b
-- title:
--   De Giorgi: solution aestrongly Measurable on
-- statement:
--   The De Giorgi construction uses the solution aestrongly Measurable on property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/LocalBounds.lean#L261-L267
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/LocalBounds.lean#L261-L267

import Definitions.hex_03.hex_b3.Def_DeGiorgi_Harnack
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
import Definitions.hex_0f.hex_d3.Def_DeGiorgi_Support_IterationConstants
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Algebra.Order.Group.OrderIso
import Mathlib.Topology.Order.Lattice
import Definitions.hex_2c.hex_e2.Def_DeGiorgi_Holder_LocalBounds
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μ1" => volume.restrict (Metric.ball (0 : E) 1)
local notation "μhalf" => volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))

theorem DeGiorgi.solution_aestronglyMeasurable_on
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ} (hsol : IsSolution A.1 u)
    {s : Set E} (hs : s ⊆ Metric.ball (0 : E) 1) :
    AEStronglyMeasurable u (volume.restrict s) := by sorry
