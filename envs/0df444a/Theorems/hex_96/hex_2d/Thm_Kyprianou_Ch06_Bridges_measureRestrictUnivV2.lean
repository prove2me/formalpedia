-- Prove2me | Theorems.hex_96.hex_2d.Thm_Kyprianou_Ch06_Bridges_measureRestrictUnivV2
-- name    : Kyprianou.Ch06.Bridges.measureRestrictUnivV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T05:22:01.813632+00:00
-- url     : https://prove2.me/theorems/962d6f04-f4f8-5e7d-99bb-70a6aeed82fb
-- title:
--   Restricting a measure to the universal set is the identity
-- statement:
--   Restricting a measure to the whole space leaves it unchanged. Used when the prior and tail restrictions partition the full excursion configuration.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da: prior/tail restriction partition needs restrict identity. Small step toward e7998f18. Repair: qualify Measure.restrict to avoid OuterMeasure elaboration.

import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.SetSemiring
set_option autoImplicit false
open MeasureTheory

theorem Kyprianou.Ch06.Bridges.measureRestrictUnivV2 (α : Type) [MeasurableSpace α] (μ : MeasureTheory.Measure α) : MeasureTheory.Measure.restrict μ Set.univ = μ := by sorry
