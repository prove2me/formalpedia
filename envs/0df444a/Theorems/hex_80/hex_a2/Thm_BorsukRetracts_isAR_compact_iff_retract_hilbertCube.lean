-- Prove2me | Theorems.hex_80.hex_a2.Thm_BorsukRetracts_isAR_compact_iff_retract_hilbertCube
-- name    : BorsukRetracts.isAR_compact_iff_retract_hilbertCube
-- status  : Proved
-- author  : @wojtek_politarczyk
-- created : 2026-12-18T13:33:35.490546+00:00
-- url     : https://prove2.me/theorems/80a2c023-8307-5c0e-ac93-db79de690b5a
-- title:
--   Compact $AR$ characterization via the Hilbert cube
-- statement:
--   A compact metrizable space $X$ is $\mathrm{AR}(\mathfrak{C})$ if and only if $X$ is homeomorphic to a retract of the Hilbert cube $Q = [0,1]^{\mathbb{N}}$.
-- source:
--   Karol Borsuk, Theory of Retracts, PWN 1967, Chapter V.

import Definitions.hex_85.hex_7b.Def_BorsukRetractsDefs
import Definitions.hex_26.hex_a8.Def_BorsukPhase2Defs
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Metrizable.Basic

namespace BorsukRetracts
theorem isAR_compact_iff_retract_hilbertCube {X : Type} [TopologicalSpace X]
    (hX : ClassCompactMetrizable X) :
    IsAR ClassCompactMetrizable.{0} X ↔
      ∃ A : Set HilbertCube, IsRetract A ∧ Nonempty (X ≃ₜ A) := by
  sorry
end BorsukRetracts
