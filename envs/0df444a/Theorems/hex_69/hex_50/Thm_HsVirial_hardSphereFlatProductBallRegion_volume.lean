-- Prove2me | Theorems.hex_69.hex_50.Thm_HsVirial_hardSphereFlatProductBallRegion_volume
-- name    : HsVirial.hardSphereFlatProductBallRegion_volume
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:32:19.979071+00:00
-- url     : https://prove2.me/theorems/69500237-7f4e-5618-923b-3590f85561bd
-- title:
--   Hs Virial: hard Sphere Flat Product Ball Region volume
-- statement:
--   The Hs Virial construction uses the hard Sphere Flat Product Ball Region volume property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L297-L358
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L297-L358

import Definitions.hex_ad.hex_08.Def_HardSphereTree
import Definitions.hex_e2.hex_f4.Def_HardSphereGeometry
import Mathlib.LinearAlgebra.Matrix.Block
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem HsVirial.hardSphereFlatProductBallRegion_volume (n : Nat) :
    (volume : Measure (Fin n × Fin 3 → ℝ)).real
        (hardSphereFlatProductBallRegion n) = hardSphereKappa ^ n := by sorry
