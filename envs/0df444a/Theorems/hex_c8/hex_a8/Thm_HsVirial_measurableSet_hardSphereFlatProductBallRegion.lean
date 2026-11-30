-- Prove2me | Theorems.hex_c8.hex_a8.Thm_HsVirial_measurableSet_hardSphereFlatProductBallRegion
-- name    : HsVirial.measurableSet_hardSphereFlatProductBallRegion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:32:07.683488+00:00
-- url     : https://prove2.me/theorems/c8a8effe-1fbc-5243-94fd-326dffc32433
-- title:
--   Hs Virial: measurable Set hard Sphere Flat Product Ball Region
-- statement:
--   The Hs Virial construction uses the measurable Set hard Sphere Flat Product Ball Region property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L235-L248
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L235-L248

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

theorem HsVirial.measurableSet_hardSphereFlatProductBallRegion (n : Nat) :
    MeasurableSet (hardSphereFlatProductBallRegion n) := by sorry
