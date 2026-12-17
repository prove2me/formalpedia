-- Prove2me | Theorems.hex_8c.hex_34.Thm_BorsukRetracts_isAE_unitInterval_normal
-- name    : BorsukRetracts.isAE_unitInterval_normal
-- status  : Proved
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T23:00:56.286587+00:00
-- url     : https://prove2.me/theorems/8c34473c-e8df-5e59-b2a3-5dad6d08b209
-- title:
--   $[0,1]$ is an absolute extensor for normal spaces
-- statement:
--   The closed unit interval $[0,1]$ is an absolute extensor for the class of all normal topological spaces.
-- source:
--   Karol Borsuk, Theory of Retracts, PWN 1967, Chapter III.

import Definitions.hex_85.hex_7b.Def_BorsukRetractsDefs
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.TietzeExtension
universe u v

namespace BorsukRetracts
theorem isAE_unitInterval_normal :
    IsAE (fun (X : Type u) [TopologicalSpace X] => NormalSpace X) (Set.Icc (0 : ℝ) 1) := by
  sorry
end BorsukRetracts
