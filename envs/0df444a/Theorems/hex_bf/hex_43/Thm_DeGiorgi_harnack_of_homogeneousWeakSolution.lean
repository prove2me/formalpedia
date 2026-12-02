-- Prove2me | Theorems.hex_bf.hex_43.Thm_DeGiorgi_harnack_of_homogeneousWeakSolution
-- name    : DeGiorgi.harnack_of_homogeneousWeakSolution
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:50:08.435498+00:00
-- url     : https://prove2.me/theorems/bf43bce3-9507-5557-a80e-95563c2f9ac1
-- title:
--   De Giorgi: harnack of homogeneous Weak Solution
-- statement:
--   Harnack, packaged directly for the equality-form local weak-solution
--   interface from Chapter 04.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Harnack.lean#L1153-L1162
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Harnack.lean#L1153-L1162

import Definitions.hex_2c.hex_e4.Def_DeGiorgi_DeGiorgiIteration
import Definitions.hex_19.hex_f3.Def_DeGiorgi_Localization
import Definitions.hex_38.hex_9b.Def_DeGiorgi_WeakHarnack
import Definitions.hex_22.hex_ce.Def_DeGiorgi_FiniteCover
import Definitions.hex_2f.hex_45.Def_DeGiorgi_ScaledBallEstimates
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
import Definitions.hex_0f.hex_d3.Def_DeGiorgi_Support_IterationConstants
import Mathlib.MeasureTheory.Function.EssSup
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Compactness.Compact
import Definitions.hex_03.hex_b3.Def_DeGiorgi_Harnack
set_option autoImplicit false
noncomputable section
open MeasureTheory
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μ1" => volume.restrict (Metric.ball (0 : E) 1)
local notation "μhalf" => volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))
set_option maxHeartbeats 5000000

theorem DeGiorgi.harnack_of_homogeneousWeakSolution
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ}
    (hu_pos : ∀ x ∈ Metric.ball (0 : E) 1, 0 < u x)
    (hweak : IsHomogeneousWeakSolution A.1 u) :
    essSup u μhalf ≤
      Real.exp (C_harnack d * A.1.Λ ^ ((1 : ℝ) / 2)) *
        essInf u μhalf := by sorry
