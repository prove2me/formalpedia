-- Prove2me | Theorems.hex_b2.hex_c2.Thm_DeGiorgi_eLpNorm_rescale_to_unitBall
-- name    : DeGiorgi.eLpNorm_rescale_to_unitBall
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:47:50.619518+00:00
-- url     : https://prove2.me/theorems/b2c2df86-5d45-56af-8b30-6b664ba4aed9
-- title:
--   De Giorgi: e Lp Norm rescale to unit Ball
-- statement:
--   The De Giorgi construction uses the e Lp Norm rescale to unit Ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/UnitBallApproximationCore/Rescaling.lean#L187-L235
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/UnitBallApproximationCore/Rescaling.lean#L187-L235

import Definitions.hex_4d.hex_41.Def_DeGiorgi_UnitBallApproximationCore_Profiles
import Definitions.hex_dc.hex_bf.Def_DeGiorgi_UnitBallApproximationCore_Rescaling
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d]

theorem DeGiorgi.eLpNorm_rescale_to_unitBall
    {p : ℝ≥0∞} {x₀ : E} {R : ℝ} {f : E → ℝ}
    (hR : 0 < R) (_hp : p ≠ 0) (hp' : p ≠ ⊤) :
    eLpNorm (fun z => f (x₀ + R • z)) p (volume.restrict (Metric.ball (0 : E) 1)) =
      ENNReal.ofReal (R⁻¹ ^ (d / p.toReal)) *
        eLpNorm f p (volume.restrict (Metric.ball x₀ R)) := by sorry
