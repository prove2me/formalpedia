-- Prove2me | Theorems.hex_da.hex_b9.Thm_BorsukRetracts_isAR_of_isRetract
-- name    : BorsukRetracts.isAR_of_isRetract
-- status  : Proved
-- author  : @wojtek_politarczyk
-- created : 2026-12-17T10:58:11.81104+00:00
-- url     : https://prove2.me/theorems/dab9bc2a-3d00-595e-930a-3aa3ffcbb46a
-- title:
--   Retracts of $AR(\mathfrak{M})$ spaces are $AR(\mathfrak{M})$
-- statement:
--   Any retract $A$ of an $\mathrm{AR}(\mathfrak{M})$ space $Y$ is itself $\mathrm{AR}(\mathfrak{M})$.
-- source:
--   Karol Borsuk, Theory of Retracts, PWN 1967, Chapter IV.

import Definitions.hex_85.hex_7b.Def_BorsukRetractsDefs
import Definitions.hex_26.hex_a8.Def_BorsukPhase2Defs
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Metrizable.Basic
universe u v

namespace BorsukRetracts
theorem isAR_of_isRetract {Y : Type u} [TopologicalSpace Y]
    (hY : IsAR ClassMetrizable.{u} Y) {A : Set Y} (hA : IsRetract A) :
    IsAR ClassMetrizable.{u} A := by
  sorry
end BorsukRetracts
