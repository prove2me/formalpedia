-- Prove2me | Theorems.hex_5c.hex_44.Thm_HsVirial_testBallIntersection_real_volume_eq_lens_norm
-- name    : HsVirial.testBallIntersection_real_volume_eq_lens_norm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:36:14.901594+00:00
-- url     : https://prove2.me/theorems/5c441c18-eb46-4013-aab5-cb45b703d9a9
-- title:
--   Hs Virial: test Ball Intersection real volume eq lens norm
-- statement:
--   The Hs Virial construction uses the test Ball Intersection real volume eq lens norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereClosePair.lean#L501-L534
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereClosePair.lean#L501-L534

import Definitions.hex_f0.hex_0d.Def_HardSphereCompound
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem HsVirial.testBallIntersection_real_volume_eq_lens_norm (d : HS3)
    (hd : ‖d‖ ≤ 1) :
    (volume : Measure HS3).real (ball (0 : HS3) 1 ∩ ball d 1) =
      hardSphereLens ‖d‖ := by sorry
