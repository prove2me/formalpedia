-- Prove2me | Theorems.hex_b8.hex_d6.Thm_BorsukRetracts_isAR_of_isAE
-- name    : BorsukRetracts.isAR_of_isAE
-- status  : Proved
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T23:25:50.647848+00:00
-- url     : https://prove2.me/theorems/b8d688a7-66f6-595e-a88a-6b9aab2101bf
-- title:
--   Every $AE(\mathfrak{M})$ metrizable space is $AR(\mathfrak{M})$
-- statement:
--   Every metrizable space $Y$ that is an absolute extensor for metrizable spaces ($\mathrm{AE}(\mathfrak{M})$) is an absolute retract for metrizable spaces ($\mathrm{AR}(\mathfrak{M})$).
-- source:
--   Karol Borsuk, Theory of Retracts, PWN 1967, Chapter III.

import Definitions.hex_85.hex_7b.Def_BorsukRetractsDefs
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.TietzeExtension
universe u v

namespace BorsukRetracts
theorem isAR_of_isAE {Y : Type u} [TopologicalSpace Y]
    (hYm : ClassMetrizable Y) (hY : IsAE ClassMetrizable.{u} Y) :
    IsAR ClassMetrizable.{u} Y := by
  sorry
end BorsukRetracts
