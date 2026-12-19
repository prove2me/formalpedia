-- Prove2me | Theorems.hex_58.hex_74.Thm_BorsukRetracts_isAR_union
-- name    : BorsukRetracts.isAR_union
-- status  : Proved
-- author  : @wojtek_politarczyk
-- created : 2026-12-18T13:24:25.064615+00:00
-- url     : https://prove2.me/theorems/587478ac-ba73-5ba7-bac9-d85e556648b2
-- title:
--   Union theorem for $AR(\mathfrak{M})$ spaces
-- statement:
--   If a metrizable space $X$ is the union of two closed $\mathrm{AR}(\mathfrak{M})$ subsets $X_1, X_2$ whose intersection $X_1 \cap X_2$ is also $\mathrm{AR}(\mathfrak{M})$, then $X$ is $\mathrm{AR}(\mathfrak{M})$.
-- source:
--   Karol Borsuk, Theory of Retracts, PWN 1967, Chapter IV.

import Definitions.hex_85.hex_7b.Def_BorsukRetractsDefs
import Definitions.hex_26.hex_a8.Def_BorsukPhase2Defs
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Metrizable.Basic
universe u v

namespace BorsukRetracts
theorem isAR_union {X : Type u} [TopologicalSpace X] (hX : ClassMetrizable X)
    {X₁ X₂ : Set X} (h₁_closed : IsClosed X₁) (h₂_closed : IsClosed X₂)
    (h_union : X₁ ∪ X₂ = Set.univ)
    (h₁ : IsAR ClassMetrizable.{u} X₁)
    (h₂ : IsAR ClassMetrizable.{u} X₂)
    (h₁₂ : IsAR ClassMetrizable.{u} (X₁ ∩ X₂ : Set X)) :
    IsAR ClassMetrizable.{u} X := by
  sorry
end BorsukRetracts
