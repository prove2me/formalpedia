-- Prove2me | Theorems.hex_bc.hex_57.Thm_BorsukRetracts_dugundji_extension_normed
-- name    : BorsukRetracts.dugundji_extension_normed
-- status  : Proved
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T23:08:51.244756+00:00
-- url     : https://prove2.me/theorems/bc57fc2f-97de-5ccf-a483-baa50b03825c
-- title:
--   Dugundji's Extension Theorem (real normed spaces)
-- statement:
--   Let $X$ be a metrizable space, $A \subseteq X$ a nonempty closed subset, and $E$ a real normed space. Every continuous map $f : C(A, E)$ admits a continuous extension $F : C(X, E)$ whose range is contained in the convex hull of $\operatorname{range}(f)$.
-- source:
--   Karol Borsuk, Theory of Retracts, PWN 1967, Chapter III; J. Dugundji, Pacific J. Math. 1 (1951), 353–367.

import Definitions.hex_85.hex_7b.Def_BorsukRetractsDefs
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.TietzeExtension
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.Basic
universe u v

namespace BorsukRetracts
theorem dugundji_extension_normed
    {X : Type u} [TopologicalSpace X] (hX : ClassMetrizable X)
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Set X} (hA_closed : IsClosed A) (hA_ne : A.Nonempty)
    (f : C(A, E)) :
    ∃ F : C(X, E), (∀ a : A, F a = f a) ∧
      Set.range F ⊆ convexHull ℝ (Set.range f) := by
  sorry
end BorsukRetracts
