-- Prove2me | Theorems.hex_5a.hex_ec.Thm_Kyprianou_Ch10_Bridges_clean_state_at_observation
-- name    : Kyprianou.Ch10.Bridges.clean_state_at_observation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:29:53.104574+00:00
-- url     : https://prove2.me/theorems/5aec1643-4108-57a3-8c90-5a7be7b4e30d
-- title:
--   Clean history and strict survival give the same nonnegative observation
-- statement:
--   If passage occurs at the observation time without an earlier negative value, absence of negative jumps forces zero at contact. Thus either convention gives the same nonnegative observation.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Bridges.clean_state_at_observation {Ω : Type*} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X) (t : Time) (ht : 0 < t) (w : Ω) :
    letI := Classical.propDecidable
    (if (∀ s : Time, s < t → 0 ≤ X.path s w) ∧ 0 ≤ X.path t w then
      Real.toNNReal (X.path t w) else 0) =
    (if (t : Mass) < Levy.firstStrictNegative X.path w then
      Real.toNNReal (X.path t w) else 0) := by sorry
