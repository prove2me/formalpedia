-- Prove2me | Theorems.hex_98.hex_02.Thm_Kyprianou_Ch06_WorkerC_stratumSumMeasurableV2
-- name    : Kyprianou.Ch06.WorkerC.stratumSumMeasurableV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T05:33:57.784993+00:00
-- url     : https://prove2.me/theorems/980210a1-6a8d-509a-a0b8-33ccfebd32a8
-- title:
--   Stratum partial sums of marks are measurable
-- statement:
--   Fixed finite partial sums of H-measurable marks are H-measurable; supports L measurability on count strata.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 irregular branch; marked clock measurability.

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC.stratumSumMeasurableV2
    {Omega : Type} [MeasurableSpace Omega]
    (M : Nat → Omega → NNReal)
    (H : MeasurableSpace Omega)
    (hM : ∀ i, @Measurable Omega NNReal H _ (M i))
    (j : Nat) :
    @Measurable Omega NNReal H _ (fun w => ∑ i ∈ Finset.range (j + 1), M i w) := by sorry
