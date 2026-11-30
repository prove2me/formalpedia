-- Prove2me | Theorems.hex_6a.hex_87.Thm_Kyprianou_Ch06_Bridges_fixedLevelAlmostEveryTimeAvoidIndependentLevelV2
-- name    : Kyprianou.Ch06.Bridges.fixedLevelAlmostEveryTimeAvoidIndependentLevelV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T22:17:24.503039+00:00
-- url     : https://prove2.me/theorems/6a87d828-152a-4d66-a4f0-313c27939e9f
-- title:
--   Fixed-level almost-everywhere atomlessness avoids an independent random level
-- statement:
--   For each fixed level, the time-process equality event has product measure zero. Tonelli over any finite independent level law and a permutation of the three product coordinates gives zero mass of the full equality event, so almost every time has zero independent-level equality probability.
-- source:
--   Kyprianou (2006), Theorem 6.16

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.fixedLevelAlmostEveryTimeAvoidIndependentLevelV2 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : Real → Omega → Real)
    (hY : Measurable (fun z : Real × Omega => Y z.1 z.2))
    (nu : Measure Real) [IsFiniteMeasure nu]
    (h : ∀ x : Real, ∀ᵐ r ∂(volume.restrict (Ioi (0 : Real))),
      P {w | Y r w = x} = 0) :
    ∀ᵐ r ∂(volume.restrict (Ioi (0 : Real))),
      (P.prod nu) {z : Omega × Real | Y r z.1 = z.2} = 0 := by
  sorry
