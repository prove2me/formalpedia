-- Prove2me | Theorems.hex_c2.hex_a6.Thm_HsVirial_hardSphereSeparatedPairRegion_add_close_volume
-- name    : HsVirial.hardSphereSeparatedPairRegion_add_close_volume
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:32:50.824209+00:00
-- url     : https://prove2.me/theorems/c2a67066-abf7-5088-a2dd-a6d297723577
-- title:
--   Hs Virial: hard Sphere Separated Pair Region add close volume
-- statement:
--   The Hs Virial construction uses the hard Sphere Separated Pair Region add close volume property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L585-L596
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L585-L596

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

theorem HsVirial.hardSphereSeparatedPairRegion_add_close_volume :
    (volume : Measure (HSPosition 3 × HSPosition 3))
        hardSphereSeparatedPairRegion +
      volume hardSphereClosePairRegion =
      volume (ball (0 : HSPosition 3) 1 ×ˢ ball (0 : HSPosition 3) 1) := by sorry
