-- Prove2me | Theorems.hex_a1.hex_e6.Thm_HsVirial_hardSphereReindexedBlockCoordinateEquiv_symm_apply
-- name    : HsVirial.hardSphereReindexedBlockCoordinateEquiv_symm_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:49:51.43953+00:00
-- url     : https://prove2.me/theorems/a1e66519-b93d-5a99-8bc8-b9025ee10dcc
-- title:
--   Hs Virial: hard Sphere Reindexed Block Coordinate Equiv symm apply
-- statement:
--   The Hs Virial construction uses the hard Sphere Reindexed Block Coordinate Equiv symm apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereForkPackingCoordinates.lean#L44-L51
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereForkPackingCoordinates.lean#L44-L51

import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Definitions.hex_c6.hex_df.Def_HardSphereForkPackingCoordinates
set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem HsVirial.hardSphereReindexedBlockCoordinateEquiv_symm_apply
    {n m q : Nat} (e : Fin (m * 2 + q) ≃ Fin n)
    (x : Fin n → HSPosition 3) (i : Fin (m * 2 + q)) :
      (hardSphereBlockCoordinateEquiv m q).symm
        (hardSphereReindexedBlockCoordinateEquiv e x) i =
      x (e i) := by sorry
