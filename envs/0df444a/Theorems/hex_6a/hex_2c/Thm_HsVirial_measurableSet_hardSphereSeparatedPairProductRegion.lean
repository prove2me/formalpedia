-- Prove2me | Theorems.hex_6a.hex_2c.Thm_HsVirial_measurableSet_hardSphereSeparatedPairProductRegion
-- name    : HsVirial.measurableSet_hardSphereSeparatedPairProductRegion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:32:58.624234+00:00
-- url     : https://prove2.me/theorems/6a2c42ba-2e06-5708-8d9f-ac2b49e406a4
-- title:
--   Hs Virial: measurable Set hard Sphere Separated Pair Product Region
-- statement:
--   The Hs Virial construction uses the measurable Set hard Sphere Separated Pair Product Region property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L715-L722
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L715-L722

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

theorem HsVirial.measurableSet_hardSphereSeparatedPairProductRegion (m : Nat) :
    MeasurableSet (hardSphereSeparatedPairProductRegion m) := by sorry
