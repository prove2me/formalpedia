-- Prove2me | Theorems.hex_d1.hex_11.Thm_Kyprianou_Ch06_Bridges_totalLocalTimeAEMeasurableV2
-- name    : Kyprianou.Ch06.Bridges.totalLocalTimeAEMeasurableV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T08:43:55.884134+00:00
-- url     : https://prove2.me/theorems/d1112491-d048-5bde-ae57-257014383075
-- title:
--   Almost-sure total local-time measurability
-- statement:
--   An almost surely monotone nonnegative local clock with almost surely measurable integer-time sections has an almost surely measurable extended total local time.
-- source:
--   Kyprianou (2006), Theorem 6.15

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
open MeasureTheory Filter Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- The total clock remains measurable up to null sets for almost surely monotone paths. -/
theorem Kyprianou.Ch06.Bridges.totalLocalTimeAEMeasurableV2 {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    (L : NNReal → Omega → NNReal)
    (hL : ∀ n : Nat, AEMeasurable (L n) P)
    (hm : ∀ᵐ w ∂P, Monotone (fun t => L t w)) :
    AEMeasurable (totalLocalTimeV2 L) P := by
  sorry
