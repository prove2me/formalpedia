-- Prove2me | Theorems.hex_b5.hex_28.Thm_Kyprianou_Ch03_exercise36_positiveExpMoments
-- name    : Kyprianou.Ch03.exercise36_positiveExpMoments
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-18T15:45:53.918062+00:00
-- url     : https://prove2.me/theorems/b52840cf-1d88-4d4d-b9ee-f57276aa44a1
-- title:
--   Kyprianou Chapter 3 Exercise 3.6: positive exponential moments
-- statement:
--   One complete independent obligation from Exercise 3.6, preserving the original process and exponential-horizon assumptions. Any conditional tail obligation uses the same positive root as the root-existence child.
-- source:
--   Kyprianou (2006), Chapter 3, Exercise 3.6

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_80.hex_e4.Def_LevyExtrema_SBA_runSup
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch03

theorem exercise36_positiveExpMoments
{Omega OmegaE : Type}
    [MeasurableSpace Omega] [MeasurableSpace OmegaE]
    (P : Measure Omega) (Q : Measure OmegaE)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Omega))
    (L : AvramDividend.Classical.SpectrallyNegativeLevy P F)
    (hNotDecreasing : ¬ (∀ᵐ omega : Omega ∂P,
      Antitone (fun t : NNReal => L.X t omega)))
    (q : ℝ) (hq : 0 < q)
    (e : OmegaE → NNReal)
    (hExponential : ∀ t : NNReal,
      (Q {eta : OmegaE | t < e eta}).toReal =
        Real.exp (-q * (t : ℝ))) :
    (∀ beta : ℝ, 0 ≤ beta →
        ∀ t : NNReal, Integrable
          (fun omega => Real.exp (beta * L.X t omega)) P) := by
  sorry

end Kyprianou.Ch03
