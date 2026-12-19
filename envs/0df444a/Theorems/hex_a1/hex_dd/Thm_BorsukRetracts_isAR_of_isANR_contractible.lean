-- Prove2me | Theorems.hex_a1.hex_dd.Thm_BorsukRetracts_isAR_of_isANR_contractible
-- name    : BorsukRetracts.isAR_of_isANR_contractible
-- status  : Proved
-- author  : @wojtek_politarczyk
-- created : 2026-12-18T14:04:10.170482+00:00
-- url     : https://prove2.me/theorems/a1dd3b3a-02a7-547e-b106-2d2ae95c40dc
-- title:
--   Contractible $ANR(\mathfrak{M})$ spaces are $AR(\mathfrak{M})$
-- statement:
--   Every contractible $\mathrm{ANR}(\mathfrak{M})$ space is $\mathrm{AR}(\mathfrak{M})$.
-- source:
--   Karol Borsuk, Theory of Retracts, PWN 1967, Chapter VI.

import Definitions.hex_85.hex_7b.Def_BorsukRetractsDefs
import Definitions.hex_26.hex_a8.Def_BorsukPhase2Defs
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Homotopy.Contractible
universe u v

namespace BorsukRetracts
theorem isAR_of_isANR_contractible {X : Type u} [TopologicalSpace X]
    (hX : IsANR ClassMetrizable.{u} X) (hC : ContractibleSpace X) :
    IsAR ClassMetrizable.{u} X := by
  sorry
end BorsukRetracts
