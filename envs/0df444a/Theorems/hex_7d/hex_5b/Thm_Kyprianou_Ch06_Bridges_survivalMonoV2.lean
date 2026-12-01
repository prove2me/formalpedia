-- Prove2me | Theorems.hex_7d.hex_5b.Thm_Kyprianou_Ch06_Bridges_survivalMonoV2
-- name    : Kyprianou.Ch06.Bridges.survivalMonoV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T04:17:07.439465+00:00
-- url     : https://prove2.me/theorems/7d5b4748-f3c6-512a-8820-2fddaf55364e
-- title:
--   Surviving-label events are antitone
-- statement:
--   If s<=t then survival past t implies survival past s. Needed for strict-tail regeneration at surviving labels in Theorem 6.15.
-- source:
--   Kyprianou (2006), Theorem 6.15, surviving-label monotonicity for canonicalExcursionStrictTailRegenerationV2.

import Mathlib.Data.NNReal.Defs
import Mathlib.MeasureTheory.SetSemiring
import Mathlib.Order.Filter.Defs
open MeasureTheory Filter
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.survivalMonoV2
    {Omega : Type} (life : Omega → WithTop NNReal) (s t : NNReal) (h : s ≤ t) :
    {w : Omega | (t : WithTop NNReal) < life w} ⊆ {w : Omega | (s : WithTop NNReal) < life w} := by sorry
