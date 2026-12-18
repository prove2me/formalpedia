-- Prove2me | Theorems.hex_5a.hex_7d.Thm_BorsukRetracts_isAE_convex_normed
-- name    : BorsukRetracts.isAE_convex_normed
-- status  : Proved
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T23:19:24.70423+00:00
-- url     : https://prove2.me/theorems/5a7dbb34-6f73-5814-8fa6-836f5e7865a0
-- title:
--   Nonempty convex subsets of normed spaces are $AE(\mathfrak{M})$
-- statement:
--   Every nonempty convex subset $C$ of a real normed space $E$ is an absolute extensor for the class $\mathfrak{M}$ of metrizable spaces.
-- source:
--   Karol Borsuk, Theory of Retracts, PWN 1967, Chapter III.

import Definitions.hex_85.hex_7b.Def_BorsukRetractsDefs
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.TietzeExtension
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.Basic
universe u v

namespace BorsukRetracts
theorem isAE_convex_normed
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC_conv : Convex ℝ C) (hC_ne : C.Nonempty) :
    IsAE ClassMetrizable.{u} C := by
  sorry
end BorsukRetracts
