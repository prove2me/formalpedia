-- Prove2me | Theorems.hex_85.hex_a1.Thm_DeGiorgi_moser_powerCutoff_memW01p_energy_of_subsolution
-- name    : DeGiorgi.moser_powerCutoff_memW01p_energy_of_subsolution
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:51:25.898188+00:00
-- url     : https://prove2.me/theorems/85a139ca-f872-51ff-bd53-bc435f8b43c1
-- title:
--   De Giorgi: moser power Cutoff mem W01p energy of subsolution
-- statement:
--   Analytic core of the Moser pre-estimate: the cutoff-power
--   `η · (u_+)^(p/2)` belongs to `W₀^{1,2}` on the outer ball and satisfies the
--   exact energy bound needed for Sobolev. The only remaining nonlinear gap is the
--   construction of the underlying `W^{1,2}` witness and its energy bound.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/PreEstimate.lean#L49-L86
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/PreEstimate.lean#L49-L86

import Definitions.hex_41.hex_07.Def_DeGiorgi_MoserIteration_CutoffPrep_WitnessConstruction
import Definitions.hex_52.hex_de.Def_DeGiorgi_MoserIteration_CutoffPrep_PreEstimate
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.moser_powerCutoff_memW01p_energy_of_subsolution
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u η : E → ℝ} {p s Cη : ℝ}
    (hp : 1 < p)
    (hs : 0 < s) (hs1 : s ≤ 1)
    (hsub : IsSubsolution A.1 u)
    (hpInt :
      IntegrableOn (fun x => |max (u x) 0| ^ p)
        (Metric.ball (0 : E) s) volume)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_nonneg : ∀ x, 0 ≤ η x)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (hη_sub_ball : tsupport η ⊆ Metric.ball (0 : E) s) :
    ∃ hwv : MemW1pWitness 2 (moserPowerCutoff (d := d) η u p) (Metric.ball (0 : E) s),
      MemW01p 2 (moserPowerCutoff (d := d) η u p) (Metric.ball (0 : E) s) ∧
      ∫ x in Metric.ball (0 : E) s, ‖hwv.weakGrad x‖ ^ 2 ∂volume ≤
        2 * Cη ^ 2 * (A.1.Λ * (p / (p - 1)) ^ 2 + 1) *
          ∫ x in Metric.ball (0 : E) s, |max (u x) 0| ^ p ∂volume := by sorry
