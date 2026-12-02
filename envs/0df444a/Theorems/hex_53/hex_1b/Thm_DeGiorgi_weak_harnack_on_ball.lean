-- Prove2me | Theorems.hex_53.hex_1b.Thm_DeGiorgi_weak_harnack_on_ball
-- name    : DeGiorgi.weak_harnack_on_ball
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:47:56.462712+00:00
-- url     : https://prove2.me/theorems/531bfd38-3aba-5b81-af77-04a090fa30e0
-- title:
--   De Giorgi: weak harnack on ball
-- statement:
--   Weak Harnack on an arbitrary ball, obtained by rescaling the unit-ball
--   Chapter 06 statement.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/ScaledBallEstimates.lean#L291-L337
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/ScaledBallEstimates.lean#L291-L337

import Definitions.hex_57.hex_90.Def_DeGiorgi_BallScaling
import Definitions.hex_19.hex_f3.Def_DeGiorgi_Localization
import Definitions.hex_38.hex_9b.Def_DeGiorgi_WeakHarnack
import Definitions.hex_2f.hex_45.Def_DeGiorgi_ScaledBallEstimates
set_option autoImplicit false
noncomputable section
open MeasureTheory
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.weak_harnack_on_ball
    (hd : 2 < (d : ℝ))
    {x₀ : E} {R : ℝ} (hR : 0 < R)
    (A : NormalizedEllipticCoeff d (Metric.ball x₀ R))
    {u : E → ℝ} {q : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (hu_pos : ∀ x ∈ Metric.ball x₀ R, 0 < u x)
    (hsuper : IsSupersolution A.1 u) :
    (((R ^ Module.finrank ℝ E)⁻¹ *
        ∫ x in Metric.ball x₀ (R / 4 : ℝ),
          |u x| ^ (q * (d : ℝ) / ((d : ℝ) - 2)) ∂volume)) ^
          (((d : ℝ) - 2) / (q * (d : ℝ))) ≤
      (C_weakHarnack d hd / (1 - q) ^ (weak_harnack_decay_exp d)) ^
        (A.1.Λ ^ ((1 : ℝ) / 2)) *
        essInf (fun z : E => u (x₀ + R • z))
          (volume.restrict (Metric.ball (0 : E) (1 / 4 : ℝ))) := by sorry
