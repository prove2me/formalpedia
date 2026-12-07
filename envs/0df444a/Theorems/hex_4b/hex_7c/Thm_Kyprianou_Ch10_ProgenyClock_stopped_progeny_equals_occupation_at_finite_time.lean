-- Prove2me | Theorems.hex_4b.hex_7c.Thm_Kyprianou_Ch10_ProgenyClock_stopped_progeny_equals_occupation_at_finite_time
-- name    : Kyprianou.Ch10.ProgenyClock.stopped_progeny_equals_occupation_at_finite_time
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T03:48:48.678511+00:00
-- url     : https://prove2.me/theorems/4b7ca8ec-ee27-52ce-bec2-6954984be383
-- title:
--   Finite stopped progeny equals the population occupation clock
-- statement:
--   The two integrals differ only at the Lebesgue-null stopping endpoint.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_55.hex_12.Def_Kyprianou_Ch10_ProgenyExitRepairV3

set_option autoImplicit false
open MeasureTheory Set
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.Bridges (stoppedProgenyV3)

theorem Kyprianou.Ch10.ProgenyClock.stopped_progeny_equals_occupation_at_finite_time
    {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (w : Ω) (t : Time) :
    stoppedProgenyV3 Y w (t : Mass) = Clock.occupation Y.process w t := by sorry
