-- Prove2me | Theorems.hex_58.hex_7d.Thm_BorsukRetracts_isANE_of_isOpen
-- name    : BorsukRetracts.isANE_of_isOpen
-- status  : Proved
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T23:04:30.420611+00:00
-- url     : https://prove2.me/theorems/587d720d-565e-5c76-8dac-41acdf4f45ee
-- title:
--   Open subsets of ANE spaces are ANE
-- statement:
--   Any open subset $U$ of an $\mathrm{ANE}(\mathfrak{K})$ space $Y$ is itself $\mathrm{ANE}(\mathfrak{K})$.
-- source:
--   Karol Borsuk, Theory of Retracts, PWN 1967, Chapter III.

import Definitions.hex_85.hex_7b.Def_BorsukRetractsDefs
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.TietzeExtension
universe u v

namespace BorsukRetracts
theorem isANE_of_isOpen {K : ∀ (X : Type u), [TopologicalSpace X] → Prop}
    {Y : Type v} [TopologicalSpace Y] (hY : IsANE K Y)
    {U : Set Y} (hU : IsOpen U) : IsANE K U := by
  sorry
end BorsukRetracts
