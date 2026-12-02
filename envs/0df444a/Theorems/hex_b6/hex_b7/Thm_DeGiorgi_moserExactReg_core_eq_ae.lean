-- Prove2me | Theorems.hex_b6.hex_b7.Thm_DeGiorgi_moserExactReg_core_eq_ae
-- name    : DeGiorgi.moserExactReg_core_eq_ae
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:47:43.684124+00:00
-- url     : https://prove2.me/theorems/b6b7cbd9-5191-565c-937f-5cccf3bb1048
-- title:
--   De Giorgi: moser Exact Reg core eq ae
-- statement:
--   The De Giorgi construction uses the moser Exact Reg core eq ae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/RegularizedEnergy.lean#L178-L346
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/RegularizedEnergy.lean#L178-L346

import Definitions.hex_ac.hex_45.Def_DeGiorgi_MoserIteration_CutoffPrep_RegularizedWitnesses
import Definitions.hex_4c.hex_72.Def_DeGiorgi_MoserIteration_CutoffPrep_RegularizedEnergy
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.moserExactReg_core_eq_ae
    {Ω : Set E}
    (Aρ : NormalizedEllipticCoeff d Ω)
    {u η : E → ℝ} {p Cη ε N : ℝ}
    [DecidablePred fun x => x ∈ tsupport η]
    (hΩ : IsOpen Ω)
    (hsub : Ω ⊆ Metric.ball (0 : E) 1)
    (hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1))
    (hε : 0 < ε) (hN : 0 ≤ N)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη) :
    let huρ : MemW1pWitness 2 u Ω := hu1.restrict hΩ hsub
    let hwPosBig : MemW1pWitness 2 (fun x => max (u x) 0) (Metric.ball (0 : E) 1) :=
      moserPosPartWitnessUnitBall (d := d) (u := u) hu1
    let hwPos : MemW1pWitness 2 (fun x => max (u x) 0) Ω :=
      hwPosBig.restrict hΩ hsub
    let hwφBig : MemW1pWitness 2 (moserExactRegTestCutoff η u ε N p) (Metric.ball (0 : E) 1) :=
      moserExactRegTestCutoffWitness (d := d) (u := u) (η := η) (ε := ε) (N := N) (p := p)
        (Cη := Cη) hε hN hu1 hη hη_bound hη_grad_bound
    let hwφ : MemW1pWitness 2 (moserExactRegTestCutoff η u ε N p) Ω :=
      hwφBig.restrict hΩ hsub
    let ψ : E → ℝ := fun x => moserExactRegTestPow ε N p (max (u x) 0)
    let ψd : E → ℝ := fun x =>
      if x ∈ tsupport η then
        deriv (moserExactRegTestPow ε N p) (max (u x) 0)
      else 1
    let Equad : E → ℝ := bilinFormIntegrandOfCoeff Aρ.1 hwPos hwPos
    let leftTerm : E → ℝ := fun x => η x ^ 2 * ψd x * Equad x
    let crossInner : E → ℝ := fun x =>
      (2 * η x * ψ x) *
        inner ℝ (matMulE (Aρ.1.a x) (hwPos.weakGrad x)) (moserFderivVec η x)
    let coreIntegrand : E → ℝ := fun x => leftTerm x + crossInner x
    coreIntegrand =ᵐ[volume.restrict Ω] bilinFormIntegrandOfCoeff Aρ.1 huρ hwφ := by sorry
