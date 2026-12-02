-- Prove2me | Theorems.hex_7c.hex_7e.Thm_DeGiorgi_linfty_subsolution_Moser
-- name    : DeGiorgi.linfty_subsolution_Moser
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:54:37.389451+00:00
-- url     : https://prove2.me/theorems/7c7e788d-7631-5d7d-a9bb-af9f3c74592c
-- title:
--   De Giorgi: linfty subsolution Moser
-- statement:
--   Moser `L^p → L∞` estimate for subsolutions on the unit ball, in the honest
--   essential/a.e. form available before the continuity upgrade.
--
--   This is the normalized-coefficient unit-ball form of the Moser local maximum
--   estimate.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/Linfty.lean#L363-L388
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/Linfty.lean#L363-L388

import Definitions.hex_ff.hex_8c.Def_DeGiorgi_MoserIteration_Iteration
import Definitions.hex_55.hex_d3.Def_DeGiorgi_MoserIteration_Linfty
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.linfty_subsolution_Moser
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ} {p₀ : ℝ} (hp₀ : 1 < p₀)
    (hsub : IsSubsolution A.1 u)
    (hposInt :
      IntegrableOn (fun x => |max (u x) 0| ^ p₀)
        (Metric.ball (0 : E) 1) volume) :
    ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))),
      |max (u x) 0| ^ p₀ ≤
      C_Moser d * A.1.Λ ^ ((d : ℝ) / 2) *
        (p₀ / (p₀ - 1)) ^ (d : ℝ) *
        ∫ x in Metric.ball (0 : E) 1, |max (u x) 0| ^ p₀ ∂volume := by sorry
