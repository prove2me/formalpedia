-- Prove2me | Theorems.hex_60.hex_4a.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionInverseClockValueContinuousV2
-- name    : Kyprianou.Ch06.Bridges.canonicalExcursionInverseClockValueContinuousV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T19:46:04.721898+00:00
-- url     : https://prove2.me/theorems/604ab001-96e7-5e8d-899e-8c3370aeb3b7
-- title:
--   Continuous local-time inverse clock attains its level
-- statement:
--   If a local-time clock is monotone, continuous and starts at zero, then at any finite excursion inverse clock the clock value equals the level. This deterministic step isolates the regular-case inverse value for Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 pp.154-157; deterministic continuous inverse value for target e7998f18 canonicalExcursionStrictTailRegenerationV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.canonicalExcursionInverseClockValueContinuousV2
    {Omega : Type}
    (L : NNReal → Omega → NNReal)
    (w : Omega)
    (hm : Monotone (fun t : NNReal => L t w))
    (hc : Continuous (fun t : NNReal => L t w))
    (h0 : L 0 w = 0)
    (s : NNReal) :
    excursionInverseClockV2 L s w ≠ ⊤ → L ((excursionInverseClockV2 L s w).untopD 0) w = s := by sorry
