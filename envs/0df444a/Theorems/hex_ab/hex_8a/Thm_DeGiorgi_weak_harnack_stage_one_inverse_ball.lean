-- Prove2me | Theorems.hex_ab.hex_8a.Thm_DeGiorgi_weak_harnack_stage_one_inverse_ball
-- name    : DeGiorgi.weak_harnack_stage_one_inverse_ball
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:36:00.36527+00:00
-- url     : https://prove2.me/theorems/ab8a058f-0a79-57de-bd04-131f775e6274
-- title:
--   De Giorgi: weak harnack stage one inverse ball
-- statement:
--   The De Giorgi construction uses the weak harnack stage one inverse ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Crossover/ExponentialIntegrability.lean#L276-L329
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Crossover/ExponentialIntegrability.lean#L276-L329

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

theorem DeGiorgi.weak_harnack_stage_one_inverse_ball
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {x₀ : E} {R : ℝ} (hR : 0 < R)
    (hsub : Metric.closedBall x₀ R ⊆ Metric.ball (0 : E) 1)
    {u : E → ℝ} {p : ℝ}
    (hp : 0 < p)
    (hu_pos : ∀ x ∈ Metric.ball (0 : E) 1, 0 < u x)
    (hsuper : IsSupersolution A.1 u) :
    (A.1.Λ * p ^ 2 + 1) ^ (-(d : ℝ) / 2) *
        ((R ^ Module.finrank ℝ E)⁻¹ *
          ∫ x in Metric.ball x₀ R, |(u x)⁻¹| ^ p ∂volume)⁻¹ ≤
      C_weakHarnack0 d *
        (essInf u (volume.restrict (Metric.ball x₀ (R / 2 : ℝ)))) ^ p := by sorry
