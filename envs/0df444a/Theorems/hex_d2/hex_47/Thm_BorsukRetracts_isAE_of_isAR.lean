-- Prove2me | Theorems.hex_d2.hex_47.Thm_BorsukRetracts_isAE_of_isAR
-- name    : BorsukRetracts.isAE_of_isAR
-- status  : Proved
-- author  : @wojtek_politarczyk
-- created : 2026-12-17T09:19:23.760043+00:00
-- url     : https://prove2.me/theorems/d24769fa-8cdb-59f8-b927-65ff4c57c453
-- title:
--   Every $AR(\mathfrak{M})$ space is $AE(\mathfrak{M})$
-- statement:
--   Every absolute retract for metrizable spaces ($\mathrm{AR}(\mathfrak{M})$) is an absolute extensor for metrizable spaces ($\mathrm{AE}(\mathfrak{M})$).
-- source:
--   Karol Borsuk, Theory of Retracts, PWN 1967, Chapter IV.

import Definitions.hex_85.hex_7b.Def_BorsukRetractsDefs
import Definitions.hex_26.hex_a8.Def_BorsukPhase2Defs
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Metrizable.Basic
universe u v

namespace BorsukRetracts
theorem isAE_of_isAR {Y : Type u} [TopologicalSpace Y]
    (hY : IsAR ClassMetrizable.{u} Y) :
    IsAE ClassMetrizable.{u} Y := by
  sorry
end BorsukRetracts
