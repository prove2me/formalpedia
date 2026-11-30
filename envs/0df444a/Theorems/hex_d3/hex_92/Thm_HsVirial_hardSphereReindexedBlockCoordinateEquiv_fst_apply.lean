-- Prove2me | Theorems.hex_d3.hex_92.Thm_HsVirial_hardSphereReindexedBlockCoordinateEquiv_fst_apply
-- name    : HsVirial.hardSphereReindexedBlockCoordinateEquiv_fst_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:53:13.516717+00:00
-- url     : https://prove2.me/theorems/d39237f1-7f45-458b-b48d-23388c1b7ada
-- title:
--   Hs Virial: hard Sphere Reindexed Block Coordinate Equiv fst apply
-- statement:
--   The Hs Virial construction uses the hard Sphere Reindexed Block Coordinate Equiv fst apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereForkPackingCoordinates.lean#L12-L17
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereForkPackingCoordinates.lean#L12-L17

import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Definitions.hex_c6.hex_df.Def_HardSphereForkPackingCoordinates
set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem HsVirial.hardSphereReindexedBlockCoordinateEquiv_fst_apply
    {n m q : Nat} (e : Fin (m * 2 + q) ≃ Fin n)
    (x : Fin n → HSPosition 3) (i : Fin m) :
    ((hardSphereReindexedBlockCoordinateEquiv e x).1 i).1 =
      x (e (Fin.castAdd q (@finProdFinEquiv m 2 (i, 0)))) := by sorry
