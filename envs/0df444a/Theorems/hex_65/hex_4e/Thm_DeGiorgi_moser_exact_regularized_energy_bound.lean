-- Prove2me | Theorems.hex_65.hex_4e.Thm_DeGiorgi_moser_exact_regularized_energy_bound
-- name    : DeGiorgi.moser_exact_regularized_energy_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:47:43.47835+00:00
-- url     : https://prove2.me/theorems/654e8fee-9809-56a5-b2af-fadb1df3229a
-- title:
--   De Giorgi: moser exact regularized energy bound
-- statement:
--   The De Giorgi construction uses the moser exact regularized energy bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/RegularizedEnergy.lean#L349-L1067
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/RegularizedEnergy.lean#L349-L1067

import Definitions.hex_ac.hex_45.Def_DeGiorgi_MoserIteration_CutoffPrep_RegularizedWitnesses
import Definitions.hex_4c.hex_72.Def_DeGiorgi_MoserIteration_CutoffPrep_RegularizedEnergy
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
set_option maxHeartbeats 1000000

theorem DeGiorgi.moser_exact_regularized_energy_bound
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u η : E → ℝ} {p ρ Cη ε N : ℝ}
    (hp : 1 < p)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hε : 0 < ε) (hN : 0 ≤ N)
    (hsub : IsSubsolution A.1 u)
    (hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1))
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_nonneg : ∀ x, 0 ≤ η x)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (hη_sub_ball : tsupport η ⊆ Metric.ball (0 : E) ρ)
    (hqual :
      ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E) ρ)),
        x ∈ tsupport η → max (u x) 0 < N)
    (hpInt : IntegrableOn (fun x => (ε + |max (u x) 0|) ^ p)
        (Metric.ball (0 : E) ρ) volume) :
    let hwReg := moserExactRegPowerCutoffWitness (d := d) (u := u) (η := η)
      (ε := ε) (N := N) (p := p) (Cη := Cη)
      hε hN hu1 hη hη_bound hη_grad_bound
    ∫ x in Metric.ball (0 : E) ρ, ‖hwReg.weakGrad x‖ ^ 2 ∂volume ≤
      2 * Cη ^ 2 * (A.1.Λ * (p / (p - 1)) ^ 2 + 1) *
        ∫ x in Metric.ball (0 : E) ρ, (ε + |max (u x) 0|) ^ p ∂volume := by sorry
