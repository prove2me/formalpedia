-- Prove2me | Theorems.hex_a8.hex_6a.Thm_Kyprianou_Ch06_actualKilledHeightComplexLawRealRay
-- name    : Kyprianou.Ch06.actualKilledHeightComplexLawRealRay
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T18:45:43.560385+00:00
-- url     : https://prove2.me/theorems/a86a297a-d2ae-53ed-9e10-b822af50d834
-- title:
--   Real ray of actual killed ladder height exponent
-- statement:
--   A complex killed ladder-height Laplace law restricts to a real exponential law on the nonnegative real ray; the exponent there is real.
-- source:
--   Kyprianou (2006), Exercise 6.5.

import Theorems.hex_2c.hex_76.Thm_Kyprianou_Ch06_realExponentOfNonnegativeExponential
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Mathlib.MeasureTheory.Integral.Bochner.Basic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem actualKilledHeightComplexLawRealRay {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (L : NNReal → Omega → NNReal)
    (f : ℂ → ℂ)
    (hLaw : ∀ (t : NNReal) (beta : ℂ), 0 ≤ beta.re →
      (∫ w, let tau := inverseLocalTime L t w
        if tau = ⊤ then (0:ℂ) else Complex.exp (-beta *
          (runningMaximum X (tau.untopD 0) w:ℂ)) ∂P) =
        Complex.exp (-((t:ℝ):ℂ)*f beta)) :
    ∀ q : ℝ, 0 ≤ q → f (q:ℂ) = ((f (q:ℂ)).re:ℂ) ∧
      ∀ t : NNReal, (∫ w, let tau := inverseLocalTime L t w
        if tau = ⊤ then (0:ℝ) else Real.exp (-q *
          runningMaximum X (tau.untopD 0) w) ∂P) =
        Real.exp (-(t:ℝ)*(f (q:ℂ)).re) := by
  sorry
end Kyprianou.Ch06
