-- Prove2me | Theorems.hex_65.hex_88.Thm_BorsukRetracts_isANR_prod
-- name    : BorsukRetracts.isANR_prod
-- status  : Proved
-- author  : @wojtek_politarczyk
-- created : 2026-12-17T14:06:12.49849+00:00
-- url     : https://prove2.me/theorems/65885210-0487-5625-b8a8-48e439dcdbf6
-- title:
--   Finite products of $ANR(\mathfrak{M})$ spaces are $ANR(\mathfrak{M})$
-- statement:
--   The product $Y_1 \times Y_2$ of two $\mathrm{ANR}(\mathfrak{M})$ spaces is an $\mathrm{ANR}(\mathfrak{M})$ space.
-- source:
--   Karol Borsuk, Theory of Retracts, PWN 1967, Chapter IV.

import Definitions.hex_85.hex_7b.Def_BorsukRetractsDefs
import Definitions.hex_26.hex_a8.Def_BorsukPhase2Defs
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Metrizable.Basic
universe u v

namespace BorsukRetracts
theorem isANR_prod {Y₁ Y₂ : Type u} [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    (h₁ : IsANR ClassMetrizable.{u} Y₁) (h₂ : IsANR ClassMetrizable.{u} Y₂) :
    IsANR ClassMetrizable.{u} (Y₁ × Y₂) := by
  sorry
end BorsukRetracts
