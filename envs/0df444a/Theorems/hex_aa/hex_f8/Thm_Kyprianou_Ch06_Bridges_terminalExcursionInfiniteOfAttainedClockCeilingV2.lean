-- Prove2me | Theorems.hex_aa.hex_f8.Thm_Kyprianou_Ch06_Bridges_terminalExcursionInfiniteOfAttainedClockCeilingV2
-- name    : Kyprianou.Ch06.Bridges.terminalExcursionInfiniteOfAttainedClockCeilingV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T08:51:26.372992+00:00
-- url     : https://prove2.me/theorems/aaf8be90-6379-5718-a0b3-4aee5fb3a87f
-- title:
--   Infinite terminal excursion from an attained clock ceiling
-- statement:
--   Infinite terminal excursion from an attained clock ceiling. At an attained finite total clock level the right inverse is infinite, while the left inverse is finite. The canonical datum then has infinite lifetime and validity yields the required mark.
-- source:
--   Kyprianou (2006), Chapter 6

import Theorems.hex_33.hex_c6.Thm_Kyprianou_Ch06_Bridges_liftValidIndexedExcursionV2
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- An attained finite ceiling with valid indexed data gives an infinite terminal mark. -/
theorem Kyprianou.Ch06.Bridges.terminalExcursionInfiniteOfAttainedClockCeilingV2 {Omega : Type} (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal) (w : Omega) (T : NNReal)
    (hmax : ∀ t : NNReal, L t w ≤ L T w)
    (hv : ∀ s z, indexedExcursionDataV2 X L s w = some z → ValidExcursionMarkV2 z) :
    ∃ m : ExcursionMarkV2, terminalExcursionV2 X L w = some m ∧
      excursionLifetimeV2 m = ⊤ := by
  sorry
