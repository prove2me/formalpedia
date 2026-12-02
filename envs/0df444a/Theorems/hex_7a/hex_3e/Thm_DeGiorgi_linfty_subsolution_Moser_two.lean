-- Prove2me | Theorems.hex_7a.hex_3e.Thm_DeGiorgi_linfty_subsolution_Moser_two
-- name    : DeGiorgi.linfty_subsolution_Moser_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:54:37.309705+00:00
-- url     : https://prove2.me/theorems/7a3ee84b-16c7-54c9-8374-f4befc5f2d9b
-- title:
--   De Giorgi: linfty subsolution Moser two
-- statement:
--   The `p = 2` anchor for Chapter 06 is already available from Chapter 05.
--
--   This is the exact normalized De Giorgi unit-ball estimate rewritten in the
--   Chapter 06 a.e. power-bound format. It is the base case that the later Moser
--   iteration should strictly improve from `p = 2` to arbitrary `p > 1`.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/Linfty.lean#L395-L479
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/Linfty.lean#L395-L479

import Definitions.hex_ff.hex_8c.Def_DeGiorgi_MoserIteration_Iteration
import Definitions.hex_55.hex_d3.Def_DeGiorgi_MoserIteration_Linfty
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.linfty_subsolution_Moser_two
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ}
    (hsub : IsSubsolution A.1 u)
    (hposInt :
      IntegrableOn (fun x => |max (u x) 0| ^ 2)
        (Metric.ball (0 : E) 1) volume) :
    ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))),
      |max (u x) 0| ^ 2 ≤
        C_Moser d * A.1.Λ ^ ((d : ℝ) / 2) *
          (2 / (2 - 1 : ℝ)) ^ (d : ℝ) *
          ∫ x in Metric.ball (0 : E) 1, |max (u x) 0| ^ 2 ∂volume := by sorry
