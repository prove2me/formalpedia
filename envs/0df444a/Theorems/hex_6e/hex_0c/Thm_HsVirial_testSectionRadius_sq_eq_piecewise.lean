-- Prove2me | Theorems.hex_6e.hex_0c.Thm_HsVirial_testSectionRadius_sq_eq_piecewise
-- name    : HsVirial.testSectionRadius_sq_eq_piecewise
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:34:40.703826+00:00
-- url     : https://prove2.me/theorems/6e0c713b-dde7-5cd7-8129-75d30a843637
-- title:
--   Hs Virial: test Section Radius sq eq piecewise
-- statement:
--   The Hs Virial construction uses the test Section Radius sq eq piecewise property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereClosePair.lean#L188-L222
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereClosePair.lean#L188-L222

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

theorem HsVirial.testSectionRadius_sq_eq_piecewise (s t : ℝ)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    testSectionRadius s t ^ 2 =
      (Ioc (s - 1) (s / 2)).indicator (fun u : ℝ => 1 - (u - s) ^ 2) t +
      (Ioc (s / 2) 1).indicator (fun u : ℝ => 1 - u ^ 2) t := by sorry
