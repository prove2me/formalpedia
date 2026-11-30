-- Prove2me | Theorems.hex_7a.hex_1d.Thm_HsVirial_intervalIntegral_hardSphereLens_mul_sq
-- name    : HsVirial.intervalIntegral_hardSphereLens_mul_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:26:19.573742+00:00
-- url     : https://prove2.me/theorems/7a1dd0b0-0872-5070-a69f-c8479e68f30c
-- title:
--   Hs Virial: interval Integral hard Sphere Lens mul sq
-- statement:
--   The Hs Virial construction uses the interval Integral hard Sphere Lens mul sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereGeometry.lean#L22-L53
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereGeometry.lean#L22-L53

import Definitions.hex_4c.hex_4d.Def_HardSphereFork
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Definitions.hex_e2.hex_f4.Def_HardSphereGeometry
set_option autoImplicit true
open HsVirial
open Set
open MeasureTheory
open intervalIntegral
open scoped Interval
noncomputable section

theorem HsVirial.intervalIntegral_hardSphereLens_mul_sq :
    (∫ s in (0 : ℝ)..1, hardSphereLens s * s ^ 2) =
      5 * Real.pi / 24 := by sorry
