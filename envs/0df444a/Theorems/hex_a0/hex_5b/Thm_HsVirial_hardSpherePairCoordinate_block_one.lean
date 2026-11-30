-- Prove2me | Theorems.hex_a0.hex_5b.Thm_HsVirial_hardSpherePairCoordinate_block_one
-- name    : HsVirial.hardSpherePairCoordinate_block_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:28:06.053217+00:00
-- url     : https://prove2.me/theorems/a05b0e83-d6f8-5c43-8d70-ff2a7f6da1c7
-- title:
--   Hs Virial: hard Sphere Pair Coordinate block one
-- statement:
--   The Hs Virial construction uses the hard Sphere Pair Coordinate block one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L433-L439
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L433-L439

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

theorem HsVirial.hardSpherePairCoordinate_block_one (p : HSPosition 3 × HSPosition 3) :
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
        (fun a => hardSpherePairCoordinateEquiv p (1, a)) = p.2 := by sorry
