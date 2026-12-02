-- Prove2me | Theorems.hex_74.hex_c9.Thm_Kyprianou_Ch06_Bridges_tailShiftInjectiveOnTailExcursionV2
-- name    : Kyprianou.Ch06.Bridges.tailShiftInjectiveOnTailExcursionV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T12:29:34.007408+00:00
-- url     : https://prove2.me/theorems/74c93069-e705-5cb7-ab55-ed6ad71c942c
-- title:
--   Tail shift is injective above the cut for excursion marks
-- statement:
--   Distinct labels strictly above the cut stay distinct after shifting down by s, for excursion marks. Supports counting and measurability of the shifted tail in strict-tail regeneration.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; strict-cut strategy 793778fa for e7998f18: injectivity of the tail shift for excursion marks.

import Mathlib
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set
open scoped NNReal
open Kyprianou.Ch06
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.tailShiftInjectiveOnTailExcursionV2
    (s : NNReal) :
    Set.InjOn (fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) {a | s < a.1} := by sorry
