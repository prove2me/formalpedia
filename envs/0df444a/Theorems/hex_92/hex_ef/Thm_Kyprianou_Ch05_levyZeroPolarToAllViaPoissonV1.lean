-- Prove2me | Theorems.hex_92.hex_ef.Thm_Kyprianou_Ch05_levyZeroPolarToAllViaPoissonV1
-- name    : Kyprianou.Ch05.levyZeroPolarToAllViaPoissonV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T23:58:45.264211+00:00
-- url     : https://prove2.me/theorems/92ef45eb-a4b5-4669-8a45-6e81dded57ed
-- title:
--   Extend zero polarity to all points by independent Poisson perturbation
-- statement:
--   For a nonzero target x, add an independent rate-one Poisson process with jumps -x. At any positive finite first hit of x, the independent count is one with strictly positive conditional probability. The perturbed process has atomless fixed-time laws and null closed finite-time ranges, so universal zero polarity implies all-point polarity.
-- source:
--   Bretagnolle (1971), Theorem 3; Kyprianou (2006), Exercise 5.9

import Mathlib
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
open MeasureTheory ProbabilityTheory Filter Set Function Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.levyZeroPolarToAllViaPoissonV1
    (hZero : ∀ {Ω : Type} [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℝ≥0 → Ω → ℝ), IsLevyProcess X P →
      (∀ t : ℝ≥0, 0 < t → ∀ x : ℝ, P {ω | X t ω = x} = 0) →
      (∀ᵐ ω ∂P, ∀ T : ℝ≥0, volume (closure ((fun t => X t ω) '' Icc 0 T)) = 0) →
      P {ω | ∃ t : ℝ≥0, 0 < t ∧ X t ω = 0} = 0)
    {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hAtom : ∀ t : ℝ≥0, 0 < t → ∀ x : ℝ, P {ω | X t ω = x} = 0)
    (hRange : ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      volume (closure ((fun t => X t ω) '' Icc 0 T)) = 0) :
    ∀ x : ℝ, P {ω | ∃ t : ℝ≥0, 0 < t ∧ X t ω = x} = 0 := by sorry
