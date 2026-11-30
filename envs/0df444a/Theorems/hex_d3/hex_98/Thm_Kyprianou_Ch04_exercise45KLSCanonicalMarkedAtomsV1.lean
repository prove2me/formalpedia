-- Prove2me | Theorems.hex_d3.hex_98.Thm_Kyprianou_Ch04_exercise45KLSCanonicalMarkedAtomsV1
-- name    : Kyprianou.Ch04.exercise45KLSCanonicalMarkedAtomsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T11:07:47.7358+00:00
-- url     : https://prove2.me/theorems/d3986b1b-2836-4fb9-8ef0-2db24baeabf6
-- title:
--   exercise45KLSCanonicalMarkedAtomsV1
-- statement:
--   On a conull event, every separated canonical Poisson window consists of a finite collection of unit marked atoms, exactly the nonzero jumps of the canonical limiting process in that window.
-- source:
--   Kyprianou (2006), Exercise 4.5

import Mathlib
import Definitions.hex_32.hex_aa.Def_Kyprianou_Ch04_Exercise4_5CertificationV3
import Definitions.hex_fe.hex_7b.Def_Kyprianou_Ch02_CompensatedSmallJumpBand
import Definitions.hex_b1.hex_ec.Def_Kyprianou_Ch02_LargeJumpProcess
open MeasureTheory ProbabilityTheory Filter Set LevyStochCalc.Poisson
open scoped NNReal ENNReal Classical
set_option autoImplicit false

open Function

namespace Kyprianou.Ch04
theorem exercise45KLSCanonicalMarkedAtomsV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℝ) [SigmaFinite ν] (hν : IsLevyMeasure ν)
    (N : PoissonRandomMeasure.{0,0,0} P ν) (b : ℝ) (T : NNReal)
    (Z : NNReal → Ω → ℝ) (hZ : IsLevyProcess Z P)
    (e : ℕ → ℝ) (he : ∀ n, 0 < e n ∧ e n < 1)
    (he0 : Tendsto e atTop (nhds 0))
    (hU : ∀ᵐ w ∂P, ∀ δ : ℝ, 0 < δ → ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ s : NNReal, s ≤ T + 1 →
        |b * (s : ℝ) + Kyprianou.largeJumpProcess P ν N s w +
          Kyprianou.compensatedSmallJumpBand P ν N (e n) s w - Z s w| < δ) :
    let L : NNReal → Ω → ℝ := fun t w => leftLim (fun u => Z u w) t
    ∀ᵐ w ∂P, ∀ (B : Set ℝ), MeasurableSet B →
      (∃ a : ℝ, 0 < a ∧ B ⊆ {x : ℝ | a < |x|}) →
      ∃ F : Finset (ℝ × ℝ),
        (N.N w).restrict (Ioc (0 : ℝ) (T : ℝ) ×ˢ B) = ∑ p ∈ F, Measure.dirac p ∧
        ∀ p, p ∈ F ↔ ∃ t : NNReal, 0 < t ∧ Z t w ≠ L t w ∧
          ((t : ℝ),Z t w - L t w) ∈ Icc (0 : ℝ) (T : ℝ) ×ˢ B ∧
          p = ((t : ℝ),Z t w - L t w) := by
  sorry
end Kyprianou.Ch04
