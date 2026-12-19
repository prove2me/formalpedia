-- Prove2me | Theorems.hex_97.hex_9a.Thm_BorsukRetracts_contractibleSpace_of_isAR
-- name    : BorsukRetracts.contractibleSpace_of_isAR
-- status  : Proved
-- author  : @wojtek_politarczyk
-- created : 2026-12-18T13:52:59.405212+00:00
-- url     : https://prove2.me/theorems/979a1a63-aaef-51ae-a88f-35ed3fa0034a
-- title:
--   Every nonempty $AR(\mathfrak{M})$ space is contractible
-- statement:
--   Every nonempty $\mathrm{AR}(\mathfrak{M})$ space is contractible.
-- source:
--   Karol Borsuk, Theory of Retracts, PWN 1967, Chapter VI.

import Definitions.hex_85.hex_7b.Def_BorsukRetractsDefs
import Definitions.hex_26.hex_a8.Def_BorsukPhase2Defs
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Homotopy.Contractible
universe u v

namespace BorsukRetracts
theorem contractibleSpace_of_isAR {X : Type u} [TopologicalSpace X] [Nonempty X]
    (hX : IsAR ClassMetrizable.{u} X) :
    ContractibleSpace X := by
  sorry
end BorsukRetracts
