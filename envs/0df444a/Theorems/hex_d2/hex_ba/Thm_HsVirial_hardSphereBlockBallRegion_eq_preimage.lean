-- Prove2me | Theorems.hex_d2.hex_ba.Thm_HsVirial_hardSphereBlockBallRegion_eq_preimage
-- name    : HsVirial.hardSphereBlockBallRegion_eq_preimage
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:28:27.518853+00:00
-- url     : https://prove2.me/theorems/d2bab8d7-a678-56bb-91cd-c9c36a7e0f03
-- title:
--   Hs Virial: hard Sphere Block Ball Region eq preimage
-- statement:
--   The Hs Virial construction uses the hard Sphere Block Ball Region eq preimage property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L260-L269
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L260-L269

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

theorem HsVirial.hardSphereBlockBallRegion_eq_preimage (n : Nat) :
    hardSphereBlockBallRegion n =
      hardSphereBlockToPositionEquiv n ⁻¹'
        hardSphereProductBallRegion n := by sorry
