-- Prove2me | Theorems.hex_82.hex_67.Thm_HsVirial_hardSphereCoordinateEquiv_apply
-- name    : HsVirial.hardSphereCoordinateEquiv_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:33:09.964654+00:00
-- url     : https://prove2.me/theorems/8267654d-7b5e-5d91-b6b6-bfe6c4c54659
-- title:
--   Hs Virial: hard Sphere Coordinate Equiv apply
-- statement:
--   The Hs Virial construction uses the hard Sphere Coordinate Equiv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L943-L947
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L943-L947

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

theorem HsVirial.hardSphereCoordinateEquiv_apply {k : Nat}
    [NeZero k] (r : HardSphereConfiguration k 3)
    (i : Fin (k - 1)) (a : Fin 3) :
    hardSphereCoordinateEquiv k r (i, a) = r i a := by sorry
