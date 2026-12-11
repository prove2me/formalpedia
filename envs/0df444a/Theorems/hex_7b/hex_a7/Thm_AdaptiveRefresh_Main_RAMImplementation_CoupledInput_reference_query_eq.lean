-- Prove2me | Theorems.hex_7b.hex_a7.Thm_AdaptiveRefresh_Main_RAMImplementation_CoupledInput_reference_query_eq
-- name    : AdaptiveRefresh.Main.RAMImplementation.CoupledInput.reference_query_eq
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-11T22:32:40.787594+00:00
-- url     : https://prove2.me/theorems/7ba74bbd-b4d1-548d-911f-a1f5f806b987
-- title:
--   The reference strategy receives the matching RAM query
-- statement:
--   At a yield with matching histories and no intervening outputs, the replayed adversary returns the update chosen by the RAM adversary on the actual query packet.

import Definitions.hex_0f.hex_e9.Def_AdaptiveRefresh_Main_RAMRepairLayout
open MeasureTheory Filter Set VehicleRoutingSurvey.Routing
open scoped Classical BigOperators ENNReal Topology

theorem AdaptiveRefresh.Main.RAMImplementation.CoupledInput.reference_query_eq : ∀ {e : AdaptiveRefresh.Main.RAMImplementation.CoupledInput} (a : e.Node),
  e.Aligned a →
    (e.actual e.horizon).stopped = Bool.true →
      ∀ (ky : ℕ) (sY next : AdaptiveRefresh.Main.InteractionState),
        e.run (ky + a.clock) = sY →
          e.step sY = next →
            sY.history = a.s.history →
              sY.outputs = a.s.outputs →
                sY.outputs.length < next.outputs.length →
                  e.strategy (AdaptiveRefresh.Main.RAMImplementation.CoupledInput.refPacket a.r) =
                    e.S (AdaptiveRefresh.Main.RAMImplementation.queryPacket sY) := by sorry
