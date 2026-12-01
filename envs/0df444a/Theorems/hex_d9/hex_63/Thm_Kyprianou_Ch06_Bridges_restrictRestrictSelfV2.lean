-- Prove2me | Theorems.hex_d9.hex_63.Thm_Kyprianou_Ch06_Bridges_restrictRestrictSelfV2
-- name    : Kyprianou.Ch06.Bridges.restrictRestrictSelfV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T02:58:47.820578+00:00
-- url     : https://prove2.me/theorems/d963cbdf-be1e-5d77-92ba-dcab3fcf9665
-- title:
--   Double restrict to same set is idempotent
-- statement:
--   Restricting a measure twice to the same set equals a single restriction. This gives prior/tail idempotence for Theorem 6.15.
-- source:
--   Supports strict-tail regeneration e7998f18: prior and tail double-restrict idempotence follows from restrictRestrictInterV2 plus inter_self. Needed to show prior/tail projections are stable for Theorem 6.15 plan 0398e7da.

import Mathlib
set_option autoImplicit false
open MeasureTheory

theorem Kyprianou.Ch06.Bridges.restrictRestrictSelfV2 (α : Type) [MeasurableSpace α] (μ : Measure α) (S : Set α) : (μ.restrict S).restrict S = μ.restrict S := by sorry
