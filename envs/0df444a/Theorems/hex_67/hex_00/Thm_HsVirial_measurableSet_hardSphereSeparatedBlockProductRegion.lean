-- Prove2me | Theorems.hex_67.hex_00.Thm_HsVirial_measurableSet_hardSphereSeparatedBlockProductRegion
-- name    : HsVirial.measurableSet_hardSphereSeparatedBlockProductRegion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:28:00.893131+00:00
-- url     : https://prove2.me/theorems/67008900-e5db-5ff2-911d-6bcdae303724
-- title:
--   Hs Virial: measurable Set hard Sphere Separated Block Product Region
-- statement:
--   The Hs Virial construction uses the measurable Set hard Sphere Separated Block Product Region property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L742-L745
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L742-L745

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

theorem HsVirial.measurableSet_hardSphereSeparatedBlockProductRegion (m q : Nat) :
    MeasurableSet (hardSphereSeparatedBlockProductRegion m q) := by sorry
