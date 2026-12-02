-- Prove2me | Theorems.hex_77.hex_ac.Thm_DeGiorgi_super_norm_fderiv_eq_norm_partials
-- name    : DeGiorgi.super_norm_fderiv_eq_norm_partials
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:06:59.525007+00:00
-- url     : https://prove2.me/theorems/77aca3a1-0fa5-56a0-a4c0-5165ffc931b1
-- title:
--   De Giorgi: super norm fderiv eq norm partials
-- statement:
--   The De Giorgi construction uses the super norm fderiv eq norm partials property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/TestFunctions.lean#L1922-L1951
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/TestFunctions.lean#L1922-L1951

import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Definitions.hex_f1.hex_b5.Def_DeGiorgi_MoserIteration
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
import Definitions.hex_d3.hex_b9.Def_DeGiorgi_Supersolutions_TestFunctions
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))
omit [NeZero d]

theorem DeGiorgi.super_norm_fderiv_eq_norm_partials
    {f : E → ℝ} {x : E} :
    ‖fderiv ℝ f x‖ =
      ‖WithLp.toLp 2
        (fun i => (fderiv ℝ f x) (EuclideanSpace.single i 1))‖ := by sorry
