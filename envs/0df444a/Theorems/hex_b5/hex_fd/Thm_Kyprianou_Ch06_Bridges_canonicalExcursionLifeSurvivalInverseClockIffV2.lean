-- Prove2me | Theorems.hex_b5.hex_fd.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionLifeSurvivalInverseClockIffV2
-- name    : Kyprianou.Ch06.Bridges.canonicalExcursionLifeSurvivalInverseClockIffV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T19:24:56.876557+00:00
-- url     : https://prove2.me/theorems/b5fd7182-bdca-5b66-b40f-765d9175a580
-- title:
--   Total local-time survival is equivalent to finiteness of the excursion inverse clock
-- statement:
--   For any local-time clock L, a deterministic local-time level s is strictly below the total local time (supremum) at a sample path if and only if the excursion inverse clock (strict infimum of times with s < L t) is finite. This is the deterministic order equivalence used for the strict-tail regeneration step in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 pp.154-157 via Bertoin 1996 stopping-time intuition; deterministic sInf/sup step for target e7998f18 canonicalExcursionStrictTailRegenerationV2 (life > s iff T_s != top). Isolated as faithful child to discharge the survival-event equivalence.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.canonicalExcursionLifeSurvivalInverseClockIffV2
    {Omega : Type} [MeasurableSpace Omega]
    (L : NNReal → Omega → NNReal)
    (s : NNReal) (w : Omega) :
    (s : WithTop NNReal) < totalLocalTimeV2 L w ↔ excursionInverseClockV2 L s w ≠ ⊤ := by sorry
