-- Prove2me | Theorems.hex_d9.hex_db.Thm_BorsukRetracts_isANE_of_isANR
-- name    : BorsukRetracts.isANE_of_isANR
-- status  : Proved
-- author  : @wojtek_politarczyk
-- created : 2026-12-17T09:31:20.772074+00:00
-- url     : https://prove2.me/theorems/d9db4733-2a19-5b37-8efc-2f6cd09df3f0
-- title:
--   Every $ANR(\mathfrak{M})$ space is $ANE(\mathfrak{M})$
-- statement:
--   Every absolute neighborhood retract for metrizable spaces ($\mathrm{ANR}(\mathfrak{M})$) is an absolute neighborhood extensor for metrizable spaces ($\mathrm{ANE}(\mathfrak{M})$).
-- source:
--   Karol Borsuk, Theory of Retracts, PWN 1967, Chapter IV.

import Definitions.hex_85.hex_7b.Def_BorsukRetractsDefs
import Definitions.hex_26.hex_a8.Def_BorsukPhase2Defs
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Metrizable.Basic
universe u v

namespace BorsukRetracts
theorem isANE_of_isANR {Y : Type u} [TopologicalSpace Y]
    (hY : IsANR ClassMetrizable.{u} Y) :
    IsANE ClassMetrizable.{u} Y := by
  sorry
end BorsukRetracts
