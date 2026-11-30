-- Prove2me | Theorems.hex_79.hex_ea.Thm_NRR_EMP_normalizedWeight_relabel
-- name    : NRR.EMP.normalizedWeight_relabel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:34:32.813446+00:00
-- url     : https://prove2.me/theorems/79ea47d8-0f72-5894-961e-bf9b57548a8d
-- title:
--   EMP: normalized Weight relabel
-- statement:
--   **Normalized equal-area weight relabeling.** The canonical normalized equal-area weight of
--   the relabeled configuration equals the original normalized weight reindexed by `σ.symm`.
--   Proved by `EMP.normalizedWeight_unique`: the reindexed weight `w ∘ σ.symm` is again equal-area
--   (via `PowerDiagram.bodyCellSet_relabel`, hence each restricted cell area is unchanged) and
--   normalized (the sum is invariant under reindexing), so by uniqueness it is *the* normalized
--   weight of the relabeled configuration.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/TestMap/EquivarianceCore.lean#L51-L65
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/TestMap/EquivarianceCore.lean#L51-L65

import Mathlib
import Definitions.hex_f3.hex_3c.Def_NRR_EMP_PowerPartitionPerimeter
import Definitions.hex_18.hex_53.Def_NRR_ConfigurationSpace
import Definitions.hex_fc.hex_20.Def_NRR_TestMap_EquivarianceCore
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR
variable {n : ℕ}

theorem NRR.EMP.normalizedWeight_relabel
    (K : Geometry.ConvexBody Plane) (hn : 0 < n)
    (σ : Equiv.Perm (Fin n)) (s : Config n) :
    EMP.normalizedWeight K (Config.relabel σ s).pts hn (Config.relabel σ s).injective_pts
      = fun i => EMP.normalizedWeight K s.pts hn s.injective_pts (σ.symm i) := by sorry
