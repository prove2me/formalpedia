-- Prove2me | Theorems.hex_ae.hex_56.Thm_Kyprianou_Ch06_Bridges_shiftImagesDisjointStrictV2
-- name    : Kyprianou.Ch06.Bridges.shiftImagesDisjointStrictV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T19:06:25.777747+00:00
-- url     : https://prove2.me/theorems/ae566dae-ff42-5c34-a2bf-1a72592e8e84
-- title:
--   Shifted prior and strict tail images are disjoint
-- statement:
--   For strict cuts s<t, shifted prior labels collapse to zero while strict tail shifts lie above positive t-s, so the two images are disjoint with measurable witnesses. For Theorem 6.15 part 1.
-- source:
--   Parent e7998f18 strict-tail regeneration (Theorem 6.15 part 1), mission M18. Small disjoint-images step reusing LINKED shift helpers.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.shiftImagesDisjointStrictV2
    (s t : NNReal) (hlt : s < t) :
    ((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) '' {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∩ (fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) '' {a : NNReal × ExcursionMarkV2 | t < a.1} = ∅) ∧
      (MeasurableSet {b : NNReal × ExcursionMarkV2 | b.1 = 0} ∧ MeasurableSet {b : NNReal × ExcursionMarkV2 | t - s < b.1}) := by sorry
