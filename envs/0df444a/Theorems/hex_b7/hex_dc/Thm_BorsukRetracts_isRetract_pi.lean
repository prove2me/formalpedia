-- Prove2me | Theorems.hex_b7.hex_dc.Thm_BorsukRetracts_isRetract_pi
-- name    : BorsukRetracts.isRetract_pi
-- status  : Proved
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T22:57:09.10252+00:00
-- url     : https://prove2.me/theorems/b7dc671b-9a4c-51b8-a461-16a68e095eb3
-- title:
--   Products of retracts are retracts
-- statement:
--   For any family of topological spaces $(X_i)_{i \in I}$ and retracts $A_i \subseteq X_i$, the product $\prod_{i \in I} A_i$ is a retract of $\prod_{i \in I} X_i$.
-- source:
--   Karol Borsuk, Theory of Retracts, PWN 1967, Chapter I.

import Definitions.hex_85.hex_7b.Def_BorsukRetractsDefs
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.TietzeExtension

namespace BorsukRetracts
theorem isRetract_pi {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    {A : ∀ i, Set (X i)} (hA : ∀ i, IsRetract (A i)) :
    IsRetract (Set.pi Set.univ A) := by
  sorry
end BorsukRetracts
