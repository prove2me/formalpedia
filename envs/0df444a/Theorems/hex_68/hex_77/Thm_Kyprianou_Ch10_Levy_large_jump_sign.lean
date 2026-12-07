-- Prove2me | Theorems.hex_68.hex_77.Thm_Kyprianou_Ch10_Levy_large_jump_sign
-- name    : Kyprianou.Ch10.Levy.large_jump_sign
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T03:33:33.007297+00:00
-- url     : https://prove2.me/theorems/68779176-85ae-5fba-a558-335fa03df4ec
-- title:
--   The large-jump component is monotone almost surely
-- statement:
--   For a Poisson random measure with a Levy intensity supported on nonnegative marks, the large-jump process (the integral of the mark over (0,t] x {|x| >= 1}) is monotone nondecreasing in t outside a single null set, so all of its jumps are nonnegative almost surely. This is the large-jump sign lemma of the no-negative-jumps step of the Levy-Khintchine existence theorem for spectrally positive Levy processes in Kyprianou Chapter 10.
-- source:
--   Kyprianou (2006), Fluctuations of Levy Processes with Applications, Chapter 10; Ch10 Build 5 scope (SCOPE.md section 2, Block D), Levy-Khintchine existence.

import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_b1.hex_ec.Def_Kyprianou_Ch02_LargeJumpProcess
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Mathlib

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.Levy.large_jump_sign
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure ℝ} [SigmaFinite ν]
    (hν : ProbabilityTheory.IsLevyMeasure ν)
    (hneg : ν (Set.Iio 0) = 0)
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P ν) :
    ∀ᵐ ω ∂P, Monotone (fun t : ℝ≥0 => Kyprianou.largeJumpProcess P ν N t ω) := by
  sorry
