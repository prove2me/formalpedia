-- Prove2me | Theorems.hex_61.hex_e5.Thm_Kyprianou_Ch06_Bridges_restrictRestrictSelfMeasV2
-- name    : Kyprianou.Ch06.Bridges.restrictRestrictSelfMeasV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:00:47.449267+00:00
-- url     : https://prove2.me/theorems/61e5da97-b537-55ce-813a-98a1d9246f3b
-- title:
--   Double restrict to measurable set is idempotent
-- statement:
--   Restricting a measure twice to the same measurable set equals a single restriction. This gives prior/tail idempotence for Theorem 6.15.
-- source:
--   Supports strict-tail regeneration e7998f18: prior and tail double-restrict idempotence follows from restrictRestrictInterV2 plus inter_self with measurability. Corrected version of restrictRestrictSelfV2 which omitted the measurability hypothesis needed for Measure.restrict_restrict. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib
set_option autoImplicit false
open MeasureTheory

theorem Kyprianou.Ch06.Bridges.restrictRestrictSelfMeasV2 (α : Type) [MeasurableSpace α] (μ : Measure α) (S : Set α) (hS : MeasurableSet S) : (μ.restrict S).restrict S = μ.restrict S := by sorry
