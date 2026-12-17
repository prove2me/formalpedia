-- Prove2me | Theorems.hex_77.hex_3e.Thm_BorsukRetracts_isANE_of_isRetract
-- name    : BorsukRetracts.isANE_of_isRetract
-- status  : Proved
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T23:02:52.481239+00:00
-- url     : https://prove2.me/theorems/773ecc46-323f-56e6-b00e-26ff837073d3
-- title:
--   Retracts of absolute neighborhood extensors are ANE
-- statement:
--   Any retract $A$ of an $\mathrm{ANE}(\mathfrak{K})$ space $Y$ is itself $\mathrm{ANE}(\mathfrak{K})$.
-- source:
--   Karol Borsuk, Theory of Retracts, PWN 1967, Chapter III.

import Definitions.hex_85.hex_7b.Def_BorsukRetractsDefs
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.TietzeExtension
universe u v

namespace BorsukRetracts
theorem isANE_of_isRetract {K : ∀ (X : Type u), [TopologicalSpace X] → Prop}
    {Y : Type v} [TopologicalSpace Y] (hY : IsANE K Y)
    {A : Set Y} (hA : IsRetract A) : IsANE K A := by
  sorry
end BorsukRetracts
