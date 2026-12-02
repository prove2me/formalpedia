-- Prove2me | Theorems.hex_b8.hex_27.Thm_DeGiorgi_linfty_subsolution_DeGiorgi_normalized
-- name    : DeGiorgi.linfty_subsolution_DeGiorgi_normalized
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T19:35:56.291176+00:00
-- url     : https://prove2.me/theorems/b82735ab-61cf-5043-a530-c95d3cfaaad0
-- title:
--   De Giorgi: linfty subsolution De Giorgi normalized
-- statement:
--   Normalized-coefficient De Giorgi `L∞` bound with the explicit scaling
--   `C(d) * Λ^(d/4)` on the unit ball.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/Linfty.lean#L1348-L1370
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/Linfty.lean#L1348-L1370

import Definitions.hex_99.hex_de.Def_DeGiorgi_DeGiorgiIteration_Recurrence
import Definitions.hex_ee.hex_c1.Def_DeGiorgi_DeGiorgiIteration_Linfty
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.linfty_subsolution_DeGiorgi_normalized
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ}
    (hsub : IsSubsolution A.1 u)
    (hposInt :
      IntegrableOn (fun x => |max (u x) 0| ^ 2)
        (Metric.ball (0 : E) 1) volume) :
    ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))),
      max (u x) 0 ≤
        C_DeGiorgi_subsolution_normalized d *
          A.1.Λ ^ ((d : ℝ) / 4) *
          Real.sqrt (∫ x in Metric.ball (0 : E) 1, |max (u x) 0| ^ 2 ∂volume) := by sorry
