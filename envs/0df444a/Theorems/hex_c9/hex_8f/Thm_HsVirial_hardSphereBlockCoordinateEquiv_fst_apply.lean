-- Prove2me | Theorems.hex_c9.hex_8f.Thm_HsVirial_hardSphereBlockCoordinateEquiv_fst_apply
-- name    : HsVirial.hardSphereBlockCoordinateEquiv_fst_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:49:34.14575+00:00
-- url     : https://prove2.me/theorems/c98fc7d9-b010-5eb9-a208-511bd6661263
-- title:
--   Hs Virial: hard Sphere Block Coordinate Equiv fst apply
-- statement:
--   The Hs Virial construction uses the hard Sphere Block Coordinate Equiv fst apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereForkPackingCoordinates.lean#L26-L30
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereForkPackingCoordinates.lean#L26-L30

import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Definitions.hex_c6.hex_df.Def_HardSphereForkPackingCoordinates
set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem HsVirial.hardSphereBlockCoordinateEquiv_fst_apply
    (m q : Nat) (x : Fin (m * 2 + q) → HSPosition 3) (i : Fin m) :
    ((hardSphereBlockCoordinateEquiv m q x).1 i).1 =
      x (Fin.castAdd q (@finProdFinEquiv m 2 (i, 0))) := by sorry
