-- Prove2me | Theorems.hex_b7.hex_48.Thm_Kyprianou_Ch06_Bridges_tailShiftPairInjV2
-- name    : Kyprianou.Ch06.Bridges.tailShiftPairInjV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T02:47:22.140163+00:00
-- url     : https://prove2.me/theorems/b7488b2f-a3ec-5984-afe9-4c350b0a1876
-- title:
--   Shifted excursion labels with marks are injective
-- statement:
--   The strict-tail shift map on labelled excursion marks is injective above the surviving level. Needed for simplicity of the shifted tail configuration in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 strict-tail regeneration; injectivity of rmapsto r-s on {r>s} carrying marks, for target e7998f18. Uses Proved shiftInjOfSubEqV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_cb.hex_52.Thm_Kyprianou_Ch06_Bridges_shiftInjOfSubEqV2
open MeasureTheory Filter
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailShiftPairInjV2
    (s : NNReal) (a b : NNReal × Kyprianou.Ch06.ExcursionMarkV2)
    (ha : s < a.1) (hb : s < b.1)
    (h : (a.1 - s, a.2) = (b.1 - s, b.2)) : a = b := by sorry
