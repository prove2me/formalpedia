-- Prove2me | Theorems.hex_a1.hex_5a.Thm_DeGiorgi_bilinForm_ball_restrict_eq_zeroExtend
-- name    : DeGiorgi.bilinForm_ball_restrict_eq_zeroExtend
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:15:43.366538+00:00
-- url     : https://prove2.me/theorems/a15acf2e-5663-5b2b-8cfe-899c52c450ff
-- title:
--   De Giorgi: bilin Form ball restrict eq zero Extend
-- statement:
--   The De Giorgi construction uses the bilin Form ball restrict eq zero Extend property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Localization.lean#L343-L393
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Localization.lean#L343-L393

import Definitions.hex_57.hex_90.Def_DeGiorgi_BallScaling
import Definitions.hex_ce.hex_77.Def_DeGiorgi_BallExtension
import Definitions.hex_9f.hex_67.Def_DeGiorgi_PositivePart
import Definitions.hex_19.hex_f3.Def_DeGiorgi_Localization
set_option autoImplicit false
noncomputable section
open MeasureTheory
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
set_option maxHeartbeats 50000

theorem DeGiorgi.bilinForm_ball_restrict_eq_zeroExtend
    {Ω : Set E} (hΩ : IsOpen Ω)
    (A : EllipticCoeff d Ω)
    {c : E} {r : ℝ} (_hr : 0 < r)
    (hsub : Metric.closedBall c r ⊆ Ω)
    {u : E → ℝ}
    (hu : MemW1pWitness 2 u Ω)
    {φ : E → ℝ}
    (hφ0 : MemH01 φ (Metric.ball c r))
    (hφ : MemW1pWitness 2 φ (Metric.ball c r)) :
    bilinFormOfCoeff (A.restrict (Metric.ball_subset_closedBall.trans hsub))
        (hu.restrict Metric.isOpen_ball (Metric.ball_subset_closedBall.trans hsub)) hφ =
      bilinFormOfCoeff A hu (ballIndicatorWitnessOn (d := d) hΩ hφ0 hφ) := by sorry
