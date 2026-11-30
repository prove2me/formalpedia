-- Prove2me | Theorems.hex_6c.hex_6d.Thm_Kyprianou_Ch06_WorkerA_bertSignedFiniteIntensityLower
-- name    : Kyprianou.Ch06.WorkerA.bertSignedFiniteIntensityLower
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T12:17:05.670653+00:00
-- url     : https://prove2.me/theorems/6c6d353f-2d9f-53f6-bdb6-beda645fdde9
-- title:
--   Signed finite-intensity lower bound with a positive margin
-- statement:
--   A positive compound Poisson sum above a threshold and an independent negative sum below a smaller threshold force a positive margin; the resulting probability is bounded below by the product of the large-mark and capped-moment bounds.
-- source:
--   Bertoin regularity criterion, necessity via finite compound Poisson approximation.

import Theorems.hex_2b.hex_cd.Thm_Kyprianou_Ch06_WorkerA_bertSignedCompoundPoissonIndependentLaw
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Real
open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.bertSignedFiniteIntensityLower (F G : Measure Real) [IsProbabilityMeasure F] [IsProbabilityMeasure G]
    (hF : ∀ᵐ x ∂F, 0 ≤ x) (hG : ∀ᵐ x ∂G, 0 ≤ x)
    (r s : NNReal) (a b : Real) (hb : 0 < b) :
    (1 - Real.exp (-(r : Real) * F.real (Ici a))) *
      (1 - (s : Real) * (∫⁻ u, ENNReal.ofReal (min b u) ∂G).toReal / b) ≤
    (KSATSingleFlip.Connect.compoundPoisson
      ((r : ENNReal) • F + ((s : ENNReal) • G).map (fun x : Real => -x))).real
      (Ici (a-b)) := by
  sorry
