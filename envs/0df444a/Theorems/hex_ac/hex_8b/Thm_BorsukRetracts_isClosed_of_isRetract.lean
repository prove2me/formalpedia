-- Prove2me | Theorems.hex_ac.hex_8b.Thm_BorsukRetracts_isClosed_of_isRetract
-- name    : BorsukRetracts.isClosed_of_isRetract
-- status  : Proved
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T22:55:50.072478+00:00
-- url     : https://prove2.me/theorems/ac8b8a16-2b44-5773-8bb6-0aba3d2e7ddd
-- title:
--   Retracts of Hausdorff spaces are closed
-- statement:
--   Every retract $A$ of a Hausdorff topological space $X$ is closed in $X$.
-- source:
--   Karol Borsuk, Theory of Retracts, PWN 1967, Chapter I.

import Definitions.hex_85.hex_7b.Def_BorsukRetractsDefs
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.TietzeExtension

namespace BorsukRetracts
theorem isClosed_of_isRetract {X : Type*} [TopologicalSpace X] [T2Space X]
    {A : Set X} (hA : IsRetract A) : IsClosed A := by
  sorry
end BorsukRetracts
