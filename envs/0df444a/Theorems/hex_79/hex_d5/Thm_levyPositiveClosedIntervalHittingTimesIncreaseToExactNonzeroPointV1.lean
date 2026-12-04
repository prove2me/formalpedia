-- Prove2me | Theorems.hex_79.hex_d5.Thm_levyPositiveClosedIntervalHittingTimesIncreaseToExactNonzeroPointV1
-- name    : levyPositiveClosedIntervalHittingTimesIncreaseToExactNonzeroPointV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:30:23.336734+00:00
-- url     : https://prove2.me/theorems/79d55aeb-8c0c-5197-8e07-6e2dd296184f
-- title:
--   Shrinking closed intervals recover the exact hitting time of a nonzero point
-- statement:
--   For a right-continuous Lévy process starting at zero, the positive hitting times of nested closed intervals shrinking to a nonzero center increase almost surely to its positive hitting time.
-- source:
--   Kyprianou (2006), Chapter 7, Theorem 7.12: proof of the resolvent criterion.

import Mathlib
import Theorems.hex_72.hex_40.Thm_Kyprianou_Ch03_quasiLeftContinuousAlongStoppingTimes
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology ENNReal
set_option autoImplicit false

theorem levyPositiveClosedIntervalHittingTimesIncreaseToExactNonzeroPointV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Ω))
    (X : NNReal → Ω → ℝ) (hX : IsLevyProcess X P)
    (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
    (hZero : ∀ᵐ w ∂P, X 0 w = 0)
    (hRight : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t)
    (x : ℝ) (hx : x ≠ 0) (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n)
    (hrM : Antitone r) (hrT : Tendsto r atTop (𝓝 0))
    (hStop : ∀ n, IsStoppingTime F (Kyprianou.Ch03.firstHittingTime X (Icc (x-r n) (x+r n)))) :
    ∀ᵐ w ∂P, Tendsto (fun n => Kyprianou.Ch03.firstHittingTime X (Icc (x-r n) (x+r n)) w)
      atTop (𝓝 (Kyprianou.Ch03.firstHittingTime X {x} w)) := by sorry
