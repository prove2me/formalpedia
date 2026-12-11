-- Prove2me | Theorems.hex_d1.hex_53.Thm_AdaptiveRefresh_Main_RAMImplementation_IncidentForestInv_after_delete_edge
-- name    : AdaptiveRefresh.Main.RAMImplementation.IncidentForestInv.after_delete_edge
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-11T22:33:40.887512+00:00
-- url     : https://prove2.me/theorems/d153b6f7-d816-5ef1-8cd5-33bfd71fb44b
-- title:
--   Deleting an incident edge preserves the rank forest
-- statement:
--   Updating the two endpoint trees and preserving memory off their update paths establishes the rank-forest invariant with this edge marked inactive.

import Definitions.hex_0f.hex_e9.Def_AdaptiveRefresh_Main_RAMRepairLayout
open MeasureTheory Filter Set VehicleRoutingSurvey.Routing
open scoped Classical BigOperators ENNReal Topology

theorem AdaptiveRefresh.Main.RAMImplementation.IncidentForestInv.after_delete_edge : ∀ {G : AdaptiveRefresh.Main.Graph} {n arena d idx : ℕ} {live : ℕ → Bool} {nm : ℕ → ℕ} {rm rm' : ℕ → ℝ},
  AdaptiveRefresh.Main.RAMImplementation.IncidentForestInv n arena d
      (AdaptiveRefresh.Main.RAMImplementation.incidentForestMask G d live) nm rm →
    ∀ (hi : idx < List.length G),
      G[idx].u ≠ G[idx].v →
        idx < 2 ^ d →
          AdaptiveRefresh.Main.RAMImplementation.ValidActiveTree rm'
              (AdaptiveRefresh.Main.RAMImplementation.vertexTreeBase arena d G[idx].u)
              (Function.update (AdaptiveRefresh.Main.RAMImplementation.incidentForestMask G d live G[idx].u)
                (2 ^ d + idx) Bool.false)
              d 1 →
            AdaptiveRefresh.Main.RAMImplementation.ValidActiveTree rm'
                (AdaptiveRefresh.Main.RAMImplementation.vertexTreeBase arena d G[idx].v)
                (Function.update (AdaptiveRefresh.Main.RAMImplementation.incidentForestMask G d live G[idx].v)
                  (2 ^ d + idx) Bool.false)
                d 1 →
              (∀ (a : ℕ),
                  (∀ y ∈ AdaptiveRefresh.Main.RAMImplementation.heapUpdatePath (2 ^ d + idx),
                      a ≠ AdaptiveRefresh.Main.RAMImplementation.vertexTreeBase arena d G[idx].u + y) →
                    (∀ y ∈ AdaptiveRefresh.Main.RAMImplementation.heapUpdatePath (2 ^ d + idx),
                        a ≠ AdaptiveRefresh.Main.RAMImplementation.vertexTreeBase arena d G[idx].v + y) →
                      rm' a = rm a) →
                AdaptiveRefresh.Main.RAMImplementation.IncidentForestInv n arena d
                  (AdaptiveRefresh.Main.RAMImplementation.incidentForestMask G d (Function.update live idx Bool.false))
                  nm rm' := by sorry
