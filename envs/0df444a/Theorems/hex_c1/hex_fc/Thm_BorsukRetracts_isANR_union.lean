-- Prove2me | Theorems.hex_c1.hex_fc.Thm_BorsukRetracts_isANR_union
-- name    : BorsukRetracts.isANR_union
-- status  : Proved
-- author  : @wojtek_politarczyk
-- created : 2026-12-18T13:24:08.817485+00:00
-- url     : https://prove2.me/theorems/c1fca51f-7c7f-5c84-9f89-19e8c9f9dec0
-- title:
--   Union theorem for $ANR(\mathfrak{M})$ spaces
-- statement:
--   If a metrizable space $X$ is the union of two closed $\mathrm{ANR}(\mathfrak{M})$ subsets $X_1, X_2$ whose intersection $X_1 \cap X_2$ is also $\mathrm{ANR}(\mathfrak{M})$, then $X$ is $\mathrm{ANR}(\mathfrak{M})$.
-- source:
--   Karol Borsuk, Theory of Retracts, PWN 1967, Chapter IV.

import Definitions.hex_85.hex_7b.Def_BorsukRetractsDefs
import Definitions.hex_26.hex_a8.Def_BorsukPhase2Defs
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Metrizable.Basic
universe u v

namespace BorsukRetracts
theorem isANR_union {X : Type u} [TopologicalSpace X] (hX : ClassMetrizable X)
    {X₁ X₂ : Set X} (h₁_closed : IsClosed X₁) (h₂_closed : IsClosed X₂)
    (h_union : X₁ ∪ X₂ = Set.univ)
    (h₁ : IsANR ClassMetrizable.{u} X₁)
    (h₂ : IsANR ClassMetrizable.{u} X₂)
    (h₁₂ : IsANR ClassMetrizable.{u} (X₁ ∩ X₂ : Set X)) :
    IsANR ClassMetrizable.{u} X := by
  sorry
end BorsukRetracts
