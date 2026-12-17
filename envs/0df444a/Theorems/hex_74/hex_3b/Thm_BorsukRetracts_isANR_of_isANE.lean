-- Prove2me | Theorems.hex_74.hex_3b.Thm_BorsukRetracts_isANR_of_isANE
-- name    : BorsukRetracts.isANR_of_isANE
-- status  : Proved
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T23:26:53.969977+00:00
-- url     : https://prove2.me/theorems/743b5431-8fb0-5d1f-a6e2-101aef9a4398
-- title:
--   Every $ANE(\mathfrak{M})$ metrizable space is $ANR(\mathfrak{M})$
-- statement:
--   Every metrizable space $Y$ that is an absolute neighborhood extensor for metrizable spaces ($\mathrm{ANE}(\mathfrak{M})$) is an absolute neighborhood retract for metrizable spaces ($\mathrm{ANR}(\mathfrak{M})$).
-- source:
--   Karol Borsuk, Theory of Retracts, PWN 1967, Chapter III.

import Definitions.hex_85.hex_7b.Def_BorsukRetractsDefs
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.TietzeExtension
universe u v

namespace BorsukRetracts
theorem isANR_of_isANE {Y : Type u} [TopologicalSpace Y]
    (hYm : ClassMetrizable Y) (hY : IsANE ClassMetrizable.{u} Y) :
    IsANR ClassMetrizable.{u} Y := by
  sorry
end BorsukRetracts
