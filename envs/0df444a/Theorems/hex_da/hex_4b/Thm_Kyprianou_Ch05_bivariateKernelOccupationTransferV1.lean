-- Prove2me | Theorems.hex_da.hex_4b.Thm_Kyprianou_Ch05_bivariateKernelOccupationTransferV1
-- name    : Kyprianou.Ch05.bivariateKernelOccupationTransferV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T00:39:11.164745+00:00
-- url     : https://prove2.me/theorems/da4b9e3c-10a0-5e93-88c3-1fda12a24d50
-- title:
--   Bivariate crossing kernel occupation transfer
-- statement:
--   Under equal fixed-time bivariate laws, the killed renewal kernel is the survival-weighted integral of the canonical marginal crossing kernels.
-- source:
--   Kyprianou (2006), Ch. 5, Exercise 5.4.

import Definitions.hex_de.hex_e2.Def_Kyprianou_Ch05_BivariateKilledSubordinator
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.bivariateKernelOccupationTransferV1
    {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Λ) [IsProbabilityMeasure Q]
    (X Y : NNReal → Ω → ℝ) (W : NNReal → Λ → ℝ × ℝ)
    (death : Ω → WithTop NNReal) (η dX dY : ℝ) (Pi U : Measure (ℝ × ℝ))
    [SigmaFinite Pi]
    (h : Kyprianou.Ch05.IsKilledBivariateSubordinator P X Y death η dX dY Pi)
    (hU : Kyprianou.Ch05.IsBivariateKilledPotential P X Y death U)
    (hW : ∀ t, Measurable (W t))
    (hLaw : ∀ t, P.map (fun w => (X t w,Y t w)) = Q.map (W t))
    (x : ℝ) (T S B A : Set ℝ) (hT : MeasurableSet T) (hS : MeasurableSet S)
    (hB : MeasurableSet B) (hA : MeasurableSet A) :
    Kyprianou.Ch05.bivariateQuadrupleKernel U Pi x T S B A =
      ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-η*t)) *
        (∫⁻ p : ℝ × ℝ, (∫⁻ z : ℝ × ℝ,
          if z.1 ∈ T ∧ p.1 ∈ S ∧ x-p.2 ∈ B ∧ p.2+z.2-x ∈ A ∧
            p.2 ≤ x ∧ x < p.2+z.2 then (1 : ENNReal) else 0 ∂Pi)
          ∂(Q.map (W t.toNNReal))) ∂volume := by sorry
