-- Prove2me | Theorems.hex_7d.hex_a9.Thm_DeGiorgi_add_const_isSupersolution_unitBall
-- name    : DeGiorgi.add_const_isSupersolution_unitBall
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:35:54.759965+00:00
-- url     : https://prove2.me/theorems/7da97261-fa1e-50f8-84df-ad8f25b9022a
-- title:
--   De Giorgi: add const is Supersolution unit Ball
-- statement:
--   The De Giorgi construction uses the add const is Supersolution unit Ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Crossover/ExponentialIntegrability.lean#L203-L211
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Crossover/ExponentialIntegrability.lean#L203-L211

import Definitions.hex_ec.hex_c0.Def_DeGiorgi_Crossover_LogGradient
import Definitions.hex_98.hex_82.Def_DeGiorgi_Crossover_ExponentialIntegrability
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Cmo" =>
  ((volume.real (Metric.ball (0 : E) 1)) ^ (-(1 / 2 : ℝ)) * C_poinc_val d)

theorem DeGiorgi.add_const_isSupersolution_unitBall
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ}
    (hsuper : IsSupersolution A.1 u)
    (ε : ℝ) :
    IsSupersolution A.1 (fun x => u x + ε) := by sorry
