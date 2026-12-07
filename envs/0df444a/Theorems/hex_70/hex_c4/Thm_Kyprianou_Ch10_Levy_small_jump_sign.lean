-- Prove2me | Theorems.hex_70.hex_c4.Thm_Kyprianou_Ch10_Levy_small_jump_sign
-- name    : Kyprianou.Ch10.Levy.small_jump_sign
-- status  : Open
-- author  : @pageman
-- created : 2026-12-07T03:33:30.355626+00:00
-- url     : https://prove2.me/theorems/70c40104-036d-5531-ae33-8bcb8189c8ff
-- title:
--   The compensated small jumps have no negative jumps (Corrected decomposition)
-- statement:
--   Let Xsmall be a Levy process whose characteristic function is exp(t times the compensated small-jump exponent over (-1,1)) for a Levy measure supported on nonnegative marks. Then outside a single null set, every left limit of Xsmall at a positive time is at most the value there: all jumps of Xsmall are nonnegative almost surely. This is the crux lemma of the no-negative-jumps step of the Levy-Khintchine existence theorem for spectrally positive Levy processes in Kyprianou Chapter 10.
-- source:
--   Kyprianou (2006), Fluctuations of Levy Processes with Applications, Chapter 10; Ch10 Build 5 scope (SCOPE.md section 2, Block D), Levy-Khintchine existence.

import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Definitions.hex_58.hex_fa.Def_LeanLevy_Levy_CompensatedIntegral
import Mathlib

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.Levy.small_jump_sign
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure ℝ} [SigmaFinite ν]
    (hν : ProbabilityTheory.IsLevyMeasure ν)
    (hneg : ν (Set.Iio 0) = 0)
    {Xsmall : ℝ≥0 → Ω → ℝ}
    (hXsmall : ProbabilityTheory.IsLevyProcess Xsmall P)
    (hchar : ∀ (t : ℝ≥0) (ξ : ℝ),
      charFun (P.map (Xsmall t)) ξ =
        Complex.exp ((((t : ℝ) : ℂ)) *
          ∫ x in Set.Ioo (-1 : ℝ) 1,
            ProbabilityTheory.levyCompensatedIntegrand ξ x ∂ν)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → ∀ l : ℝ,
      Tendsto (fun s => Xsmall s ω) (nhdsWithin t (Set.Iio t)) (nhds l) →
        l ≤ Xsmall t ω := by
  sorry
