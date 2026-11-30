-- Prove2me | Theorems.hex_a7.hex_e9.Thm_HsVirial_hardSphereClosePairRegion_subset_product
-- name    : HsVirial.hardSphereClosePairRegion_subset_product
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:28:40.123444+00:00
-- url     : https://prove2.me/theorems/a7e98e3e-79bf-572a-b088-e49f0fada2c8
-- title:
--   Hs Virial: hard Sphere Close Pair Region subset product
-- statement:
--   The Hs Virial construction uses the hard Sphere Close Pair Region subset product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L579-L583
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L579-L583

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

theorem HsVirial.hardSphereClosePairRegion_subset_product :
    hardSphereClosePairRegion ⊆
      ball (0 : HSPosition 3) 1 ×ˢ ball (0 : HSPosition 3) 1 := by sorry
