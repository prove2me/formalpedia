-- Prove2me | Theorems.hex_b3.hex_fc.Thm_Kyprianou_Ch05_stableGammaNormalizationV1
-- name    : Kyprianou.Ch05.stableGammaNormalizationV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T10:10:02.421497+00:00
-- url     : https://prove2.me/theorems/b3fc1866-1fb2-49eb-adcd-d3855914aa91
-- title:
--   Stable joint passage Gamma normalisation
-- statement:
--   Stable joint passage Gamma normalisation
-- source:
--   Kyprianou (2006), Exercise 5.6(iii), pp. 135–136, 325–326

import Mathlib
set_option autoImplicit false

theorem Kyprianou.Ch05.stableGammaNormalizationV1 (alpha : Real) (ha : 0 < alpha) (hb : alpha < 1) : 1 / (Real.Gamma alpha * (-Real.Gamma (-alpha))) = alpha * Real.sin (Real.pi * alpha) / Real.pi := by sorry
