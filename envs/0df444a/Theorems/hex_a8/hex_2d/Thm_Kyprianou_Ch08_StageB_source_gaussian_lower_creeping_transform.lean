-- Prove2me | Theorems.hex_a8.hex_2d.Thm_Kyprianou_Ch08_StageB_source_gaussian_lower_creeping_transform
-- name    : Kyprianou.Ch08.StageB.source_gaussian_lower_creeping_transform
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T11:39:11.627467+00:00
-- url     : https://prove2.me/theorems/a82d01d1-e40f-5b74-8495-b8c94b7dac5d
-- title:
--   Gaussian lower-creeping probability: continuity and the Laplace transform
-- statement:
--   With positive Gaussian variance, let p(a) be the probability of contact at the first strict lower passage of the level −a during a finite time, with the process started at zero. The function p is continuous on the nonnegative half-line. For β above Φ(0), its Laplace transform is half the Gaussian variance multiplied by (β−Φ(0))/ψ(β). This is the lower ladder renewal-transform form of the Gaussian creeping formula.
-- source:
--   Kyprianou (2006), Chapter 8, Exercise 8.6, via the descending ladder height process.

import Definitions.hex_74.hex_95.Def_Kyprianou_Ch08_Exercise86_v3

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
open Kyprianou.Ch08 Kyprianou.Ch08.StageB

theorem Kyprianou.Ch08.StageB.source_gaussian_lower_creeping_transform
    {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ) (W : ℝ → ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hW : HasSourceScaleFamily ψ W) (hσ : 0 < D.gaussianCoefficient ^ 2) :
    let p := fun a : ℝ => (P {ω | postPassageValue D.X
      (tauMinus D.X (-a) ω) ω = some (-a)}).toReal
    ContinuousOn p (Ici 0) ∧
      ∀ β : ℝ, Phi ψ 0 < β →
        IntegrableOn (fun a : ℝ => Real.exp (-β * a) * p a) (Ioi 0) ∧
        (∫ a in Ioi (0 : ℝ), Real.exp (-β * a) * p a ∂volume) =
          (D.gaussianCoefficient ^ 2 / 2) * ((β - Phi ψ 0) / ψ β) := by
  sorry
