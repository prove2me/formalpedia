-- Prove2me | Theorems.hex_84.hex_7e.Thm_Kyprianou_Ch07_iidEricksonFinitePositiveRatioDown
-- name    : Kyprianou.Ch07.iidEricksonFinitePositiveRatioDown
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T05:18:32.878462+00:00
-- url     : https://prove2.me/theorems/847ef9fe-7c05-5dd7-bbcb-d8560478771e
-- title:
--   Erickson finite positive-mark test implies negative normalised drift
-- statement:
--   If both first-moment parts are infinite and the positive-jump mark-ratio test is finite, then the signed normalised random walk tends almost surely to negative infinity.
-- source:
--   Erickson (1973), The strong law of large numbers when the mean is undefined, Theorem 2 and Corollary 1.

import Mathlib
import Definitions.hex_b9.hex_82.Def_Kyprianou_Ch07_EricksonIIDCriteria
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch07
open scoped ENNReal BigOperators Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.iidEricksonFinitePositiveRatioDown : IIDMarkEricksonDownCriterion := by
  sorry
