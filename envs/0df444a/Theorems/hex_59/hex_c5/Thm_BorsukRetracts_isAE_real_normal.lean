-- Prove2me | Theorems.hex_59.hex_c5.Thm_BorsukRetracts_isAE_real_normal
-- name    : BorsukRetracts.isAE_real_normal
-- status  : Proved
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T23:00:23.305645+00:00
-- url     : https://prove2.me/theorems/59c54b50-062c-5f5a-9067-b69b4c3e9b5f
-- title:
--   $\mathbb{R}$ is an absolute extensor for normal spaces
-- statement:
--   The real line $\mathbb{R}$ is an absolute extensor for the class of all normal topological spaces (Tietze's extension theorem).
-- source:
--   Karol Borsuk, Theory of Retracts, PWN 1967, Chapter III.

import Definitions.hex_85.hex_7b.Def_BorsukRetractsDefs
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.TietzeExtension
universe u v

namespace BorsukRetracts
theorem isAE_real_normal :
    IsAE (fun (X : Type u) [TopologicalSpace X] => NormalSpace X) ℝ := by
  sorry
end BorsukRetracts
