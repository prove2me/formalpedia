-- Prove2me | Theorems.hex_af.hex_38.Thm_HsVirial_hardSphereSeparatedBlockProductRegion_volume
-- name    : HsVirial.hardSphereSeparatedBlockProductRegion_volume
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:28:02.856133+00:00
-- url     : https://prove2.me/theorems/af387aca-930f-534e-b390-dfd0b269279d
-- title:
--   Hs Virial: hard Sphere Separated Block Product Region volume
-- statement:
--   The Hs Virial construction uses the hard Sphere Separated Block Product Region volume property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L747-L761
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L747-L761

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

theorem HsVirial.hardSphereSeparatedBlockProductRegion_volume (m q : Nat) :
    (volume : Measure ((Fin m → (HSPosition 3 × HSPosition 3)) ×
      (Fin q → HSPosition 3))).real
        (hardSphereSeparatedBlockProductRegion m q) =
      ((volume : Measure (HSPosition 3 × HSPosition 3)).real
        hardSphereSeparatedPairRegion) ^ m * hardSphereKappa ^ q := by sorry
