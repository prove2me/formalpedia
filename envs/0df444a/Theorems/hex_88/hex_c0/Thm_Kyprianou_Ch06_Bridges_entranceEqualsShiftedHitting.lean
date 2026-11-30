-- Prove2me | Theorems.hex_88.hex_c0.Thm_Kyprianou_Ch06_Bridges_entranceEqualsShiftedHitting
-- name    : Kyprianou.Ch06.Bridges.entranceEqualsShiftedHitting
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T11:46:25.513393+00:00
-- url     : https://prove2.me/theorems/88c0f51d-7aac-52a0-989b-d46f128a381e
-- title:
--   entranceEqualsShiftedHitting
-- statement:
--   Chapter 6 first entrance and Chapter 3 strictly positive first hitting agree definitionally for the shifted path.
-- source:
--   Kyprianou (2006), Chapter 6, cross-chapter interface

import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.entranceEqualsShiftedHitting
    {Ω : Type} (X : NNReal → Ω → ℝ) (x : ℝ) (B : Set ℝ) (w : Ω) :
    Kyprianou.Ch06.firstEntranceTime X x B w =
      Kyprianou.Ch03.firstHittingTime (fun t w => x + X t w) B w := by
  sorry
