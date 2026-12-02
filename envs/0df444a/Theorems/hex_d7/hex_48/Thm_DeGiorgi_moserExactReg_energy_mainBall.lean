-- Prove2me | Theorems.hex_d7.hex_48.Thm_DeGiorgi_moserExactReg_energy_mainBall
-- name    : DeGiorgi.moserExactReg_energy_mainBall
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:48:38.344591+00:00
-- url     : https://prove2.me/theorems/d748dadd-ef6c-5de8-ab7e-0b66cedcaf89
-- title:
--   De Giorgi: moser Exact Reg energy main Ball
-- statement:
--   The De Giorgi construction uses the moser Exact Reg energy main Ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/RegularizedEnergy.lean#L1098-L1133
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/RegularizedEnergy.lean#L1098-L1133

import Definitions.hex_ac.hex_45.Def_DeGiorgi_MoserIteration_CutoffPrep_RegularizedWitnesses
import Definitions.hex_4c.hex_72.Def_DeGiorgi_MoserIteration_CutoffPrep_RegularizedEnergy
import Theorems.hex_4c.hex_ec.Thm_DeGiorgi_moserEpsSeq_pos

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.moserExactReg_energy_mainBall
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u η : E → ℝ} {p ρ Cη N : ℝ}
    (hp : 1 < p)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hN : 0 ≤ N)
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
    (hpInt : ∀ n,
      IntegrableOn (fun x => (moserEpsSeq n + |max (u x) 0|) ^ p)
        (Metric.ball (0 : E) ρ) volume) :
    ∀ n,
      let hwReg :=
        moserExactRegPowerCutoffWitness (d := d) (u := u) (η := η)
          (ε := moserEpsSeq n) (N := N) (p := p) (Cη := Cη)
          (moserEpsSeq_pos n) hN hu1 hη hη_bound hη_grad_bound
      ∫ x in Metric.ball (0 : E) ρ, ‖hwReg.weakGrad x‖ ^ 2 ∂volume ≤
        2 * Cη ^ 2 * (A.1.Λ * (p / (p - 1)) ^ 2 + 1) *
          ∫ x in Metric.ball (0 : E) ρ, (moserEpsSeq n + |max (u x) 0|) ^ p ∂volume := by sorry
