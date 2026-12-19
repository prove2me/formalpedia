-- Prove2me | Theorems.hex_90.hex_a8.Thm_BorsukRetracts_isANR_compact_iff_neighborhoodRetract_hilbertCube
-- name    : BorsukRetracts.isANR_compact_iff_neighborhoodRetract_hilbertCube
-- status  : Proved
-- author  : @wojtek_politarczyk
-- created : 2026-12-18T13:43:14.974927+00:00
-- url     : https://prove2.me/theorems/90a81edd-e0e4-584a-80b8-ff391e8f8fee
-- title:
--   Compact $ANR$ characterization via the Hilbert cube
-- statement:
--   A compact metrizable space $X$ is $\mathrm{ANR}(\mathfrak{C})$ if and only if $X$ is homeomorphic to a neighborhood retract of the Hilbert cube $Q = [0,1]^{\mathbb{N}}$.
-- source:
--   Karol Borsuk, Theory of Retracts, PWN 1967, Chapter V.

import Definitions.hex_85.hex_7b.Def_BorsukRetractsDefs
import Definitions.hex_26.hex_a8.Def_BorsukPhase2Defs
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Metrizable.Basic

namespace BorsukRetracts
theorem isANR_compact_iff_neighborhoodRetract_hilbertCube {X : Type} [TopologicalSpace X]
    (hX : ClassCompactMetrizable X) :
    IsANR ClassCompactMetrizable.{0} X ↔
      ∃ A : Set HilbertCube, IsNeighborhoodRetract A ∧ Nonempty (X ≃ₜ A) := by
  sorry
end BorsukRetracts
