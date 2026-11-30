-- Prove2me | Theorems.hex_b8.hex_82.Thm_Kyprianou_Ch04_finiteBandSharedSampledMartingalesV1
-- name    : Kyprianou.Ch04.finiteBandSharedSampledMartingalesV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T07:37:35.924592+00:00
-- url     : https://prove2.me/theorems/b882d239-6ba7-4758-beda-301d164c5d39
-- title:
--   finiteBandSharedSampledMartingalesV1
-- statement:
--   All deterministic finite-band compensated processes are martingales on the same sampled time filtration.
-- source:
--   Kyprianou (2006), Exercise 4.5

import Mathlib
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
open LevyStochCalc.Poisson MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch04.finiteBandSharedSampledMartingalesV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℝ) [SigmaFinite ν] (N : PoissonRandomMeasure.{0,0,0} P ν)
    (B : ℕ → Set ℝ) (hB : ∀ i, MeasurableSet (B i))
    (hf : ∀ i, ν (B i) < ⊤) (hi : ∀ i, Integrable (fun x : ℝ => x) (ν.restrict (B i)))
    (s : ℕ → NNReal) (hs : Monotone s) :
    ∃ F : Filtration ℕ inferInstance, ∀ i, Martingale
      (fun j w => (∫ z in Ioc (0:ℝ) (s j:ℝ) ×ˢ B i, z.2 ∂(N.N w)) -
        (s j:ℝ) * ∫ x in B i, x ∂ν) F P := by
  sorry
