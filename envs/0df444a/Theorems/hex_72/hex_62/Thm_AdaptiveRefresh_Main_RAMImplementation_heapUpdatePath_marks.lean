-- Prove2me | Theorems.hex_72.hex_62.Thm_AdaptiveRefresh_Main_RAMImplementation_heapUpdatePath_marks
-- name    : AdaptiveRefresh.Main.RAMImplementation.heapUpdatePath_marks
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-11T22:44:00.28957+00:00
-- url     : https://prove2.me/theorems/7262f262-c77b-5470-b0e5-d2e8a2c8236b
-- title:
--   The update path identifies active ancestors
-- statement:
--   For a live leaf, a node within the given subtree contains that leaf exactly when the node is on its parent path.

import Definitions.hex_0f.hex_e9.Def_AdaptiveRefresh_Main_RAMRepairLayout
open MeasureTheory Filter Set VehicleRoutingSurvey.Routing
open scoped Classical BigOperators ENNReal Topology

theorem AdaptiveRefresh.Main.RAMImplementation.heapUpdatePath_marks : ∀ (alive : ℕ → Bool) (leaf d q node : ℕ),
  alive leaf = Bool.true →
    0 < q →
      q ≤ node →
        node < 2 * q →
          2 ^ d * q ≤ leaf →
            leaf < 2 ^ d * (2 * q) →
              AdaptiveRefresh.Main.RAMImplementation.MarksActiveAncestors alive leaf
                (AdaptiveRefresh.Main.RAMImplementation.heapUpdatePath leaf) d node := by sorry
