-- Prove2me | Theorems.hex_78.hex_8a.Thm_HsVirial_hardSphereSeparatedPairRegion_eq_product_sdiff_close
-- name    : HsVirial.hardSphereSeparatedPairRegion_eq_product_sdiff_close
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:28:38.681789+00:00
-- url     : https://prove2.me/theorems/788ae3fb-9eef-5069-8420-693bb7961f2d
-- title:
--   Hs Virial: hard Sphere Separated Pair Region eq product sdiff close
-- statement:
--   The Hs Virial construction uses the hard Sphere Separated Pair Region eq product sdiff close property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L562-L577
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L562-L577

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

theorem HsVirial.hardSphereSeparatedPairRegion_eq_product_sdiff_close :
    hardSphereSeparatedPairRegion =
      (ball (0 : HSPosition 3) 1 ×ˢ ball (0 : HSPosition 3) 1) \
        hardSphereClosePairRegion := by sorry
