-- Prove2me | Theorems.hex_cf.hex_94.Thm_Kyprianou_Ch06_Bridges_pointwiseCanonicalMarkMeasurableV2
-- name    : Kyprianou.Ch06.Bridges.pointwiseCanonicalMarkMeasurableV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:47:31.393499+00:00
-- url     : https://prove2.me/theorems/cf9433a0-faa7-59f0-b7ab-a6797d3488e7
-- title:
--   Canonical excursion mark measurability on valid coordinate paths
-- statement:
--   On any measurable space of valid coordinate paths, the canonical indexed excursion mark at a measurable label is measurable, without a probability-space completeness hypothesis.
-- source:
--   Kyprianou (2006), Theorem 6.15

import Mathlib
import Theorems.hex_e4.hex_66.Thm_Kyprianou_Ch06_Bridges_universalMonotoneInverseClockV2
import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
import Theorems.hex_d6.hex_7c.Thm_Kyprianou_Ch06_canonicalPathMeasurablePrefixSupremum
import Theorems.hex_03.hex_eb.Thm_Kyprianou_Ch06_Bridges_excursionDepthDenseCoordinatesV2
import Theorems.hex_33.hex_c6.Thm_Kyprianou_Ch06_Bridges_liftValidIndexedExcursionV2
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.pointwiseCanonicalMarkMeasurableV2 {Omega : Type} [MeasurableSpace Omega]
    (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (s : Omega → NNReal)
    (hX : ∀ t, Measurable (X t)) (hL : ∀ t, Measurable (L t))
    (hs : Measurable s) (hm : ∀ w, Monotone (fun t => L t w))
    (h0 : ∀ w, X 0 w = 0)
    (hrc : ∀ w t, ContinuousWithinAt (fun u => X u w) (Ici t) t)
    (hB : ∀ w t, BddAbove ((fun r => X r w) '' Icc 0 t))
    (hv : ∀ w s z, indexedExcursionDataV2 X L s w = some z →
      ValidExcursionMarkV2 z) :
    Measurable (fun w => indexedExcursionV2 X L (s w) w) := by
  sorry
