-- Prove2me | Theorems.hex_d7.hex_08.Thm_HsVirial_hardSphereSeparatedPairProductRegion_volume
-- name    : HsVirial.hardSphereSeparatedPairProductRegion_volume
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:33:09.049122+00:00
-- url     : https://prove2.me/theorems/d7081b6b-3211-50ad-937c-4aeb525be658
-- title:
--   Hs Virial: hard Sphere Separated Pair Product Region volume
-- statement:
--   The Hs Virial construction uses the hard Sphere Separated Pair Product Region volume property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L724-L735
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L724-L735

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

theorem HsVirial.hardSphereSeparatedPairProductRegion_volume (m : Nat) :
    (volume : Measure (Fin m → (HSPosition 3 × HSPosition 3))).real
        (hardSphereSeparatedPairProductRegion m) =
      ((volume : Measure (HSPosition 3 × HSPosition 3)).real
        hardSphereSeparatedPairRegion) ^ m := by sorry
