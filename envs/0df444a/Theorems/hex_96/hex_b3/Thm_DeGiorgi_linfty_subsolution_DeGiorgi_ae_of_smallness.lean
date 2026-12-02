-- Prove2me | Theorems.hex_96.hex_b3.Thm_DeGiorgi_linfty_subsolution_DeGiorgi_ae_of_smallness
-- name    : DeGiorgi.linfty_subsolution_DeGiorgi_ae_of_smallness
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T19:35:02.479177+00:00
-- url     : https://prove2.me/theorems/96b3c9f7-1bfe-54d3-89c7-132000326b76
-- title:
--   De Giorgi: linfty subsolution De Giorgi ae of smallness
-- statement:
--   A.e. `L∞` bound on the half-ball in the small-data De Giorgi regime.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/Linfty.lean#L1044-L1071
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/Linfty.lean#L1044-L1071

import Definitions.hex_99.hex_de.Def_DeGiorgi_DeGiorgiIteration_Recurrence
import Definitions.hex_ee.hex_c1.Def_DeGiorgi_DeGiorgiIteration_Linfty
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]

theorem DeGiorgi.linfty_subsolution_DeGiorgi_ae_of_smallness
    {u : E → ℝ} {x₀ : E} {K lamStar : ℝ}
    (hd : 2 < (d : ℝ))
    (hK : 0 < K) (hLamStar : 0 < lamStar)
    (hStarInt :
      IntegrableOn (fun x => |positivePartSub u lamStar x| ^ 2)
        (Metric.ball x₀ (1 / 2 : ℝ)) volume)
    (hAint :
      ∀ n,
        IntegrableOn (fun x => |positivePartSub u (deGiorgiLevel lamStar n) x| ^ 2)
          (Metric.ball x₀ (deGiorgiRadius n)) volume)
    (hpre :
      ∀ n,
        deGiorgiEnergySeq u x₀ lamStar (n + 1) ≤
          K / ((deGiorgiRadius n - deGiorgiRadius (n + 1)) ^ 2 *
            (deGiorgiLevel lamStar (n + 1) - deGiorgiLevel lamStar n) ^ (4 / (d : ℝ))) *
          deGiorgiEnergySeq u x₀ lamStar n ^ (1 + 2 / (d : ℝ)))
    (hsmall :
      deGiorgiEnergySeq u x₀ lamStar 0 ≤
        (deGiorgiRecurrenceCoeff d K lamStar) ^ (-(1 : ℝ) / (2 / (d : ℝ))) *
          (deGiorgiRecurrenceBase d) ^ (-(1 : ℝ) / (2 / (d : ℝ)) ^ 2)) :
    ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ (1 / 2 : ℝ))),
      max (u x) 0 ≤ lamStar := by sorry
