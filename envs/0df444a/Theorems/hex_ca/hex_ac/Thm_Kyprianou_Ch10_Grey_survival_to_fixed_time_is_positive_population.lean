-- Prove2me | Theorems.hex_ca.hex_ac.Thm_Kyprianou_Ch10_Grey_survival_to_fixed_time_is_positive_population
-- name    : Kyprianou.Ch10.Grey.survival_to_fixed_time_is_positive_population
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:56:15.005612+00:00
-- url     : https://prove2.me/theorems/caaccfac-26c4-581d-a867-61d4093096d2
-- title:
--   The actual extinction clock agrees with survival at a fixed time
-- statement:
--   A zero hit strictly before observation cannot revive at that fixed time. When the first zero infimum equals observation, original-path right continuity forces zero there too.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Mathlib.Topology.Instances.NNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (extinction)

theorem Kyprianou.Ch10.Grey.survival_to_fixed_time_is_positive_population {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (T : Mechanism.Parameters)
    (hM : HasPathMarkov Y) (hCd : HasCadlagPaths Y)
    (hY : HasIdentifiedMechanism Y T) (x t : Time) (ht : 0 < t) :
    ∀ᵐ w ∂Y.law x, ((t : Mass) < extinction Y w ↔ Y.process t w ≠ 0) := by sorry
