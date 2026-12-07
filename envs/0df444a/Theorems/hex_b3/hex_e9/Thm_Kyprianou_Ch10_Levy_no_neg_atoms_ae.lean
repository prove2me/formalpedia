-- Prove2me | Theorems.hex_b3.hex_e9.Thm_Kyprianou_Ch10_Levy_no_neg_atoms_ae
-- name    : Kyprianou.Ch10.Levy.no_neg_atoms_ae
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T03:33:29.964604+00:00
-- url     : https://prove2.me/theorems/b3e99eae-0dc8-5c47-b70e-e096a83b06ae
-- title:
--   The Poisson random measure puts no mass on negative marks
-- statement:
--   For a Poisson random measure with a Levy intensity supported on nonnegative marks, outside a single null set the random measure gives mass zero to (0,t] x (-inf,0] for every t. The count on a zero-intensity set is Poisson(0), hence zero almost surely; a countable union over rational times plus monotonicity in t gives one null set for all t. This is the no-negative-atoms lemma of the no-negative-jumps step of the Levy-Khintchine existence theorem for spectrally positive Levy processes in Kyprianou Chapter 10.
-- source:
--   Kyprianou (2006), Fluctuations of Levy Processes with Applications, Chapter 10; Ch10 Build 5 scope (SCOPE.md section 2, Block D), Levy-Khintchine existence.

import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Mathlib

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.Levy.no_neg_atoms_ae
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure ℝ} [SigmaFinite ν]
    (hν : ProbabilityTheory.IsLevyMeasure ν)
    (hneg : ν (Set.Iio 0) = 0)
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P ν) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, N.N ω (Set.Ioc 0 (t : ℝ) ×ˢ Set.Iio 0) = 0 := by
  sorry
