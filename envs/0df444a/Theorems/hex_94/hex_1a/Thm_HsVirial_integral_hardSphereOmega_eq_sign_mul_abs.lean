-- Prove2me | Theorems.hex_94.hex_1a.Thm_HsVirial_integral_hardSphereOmega_eq_sign_mul_abs
-- name    : HsVirial.integral_hardSphereOmega_eq_sign_mul_abs
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:24:42.032511+00:00
-- url     : https://prove2.me/theorems/941aca6f-c5ce-5195-93f2-face8d0d6e86
-- title:
--   Hs Virial: integral hard Sphere Omega eq sign mul abs
-- statement:
--   The Hs Virial construction uses the integral hard Sphere Omega eq sign mul abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereNBC.lean#L459-L473
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereNBC.lean#L459-L473

import Definitions.hex_e8.hex_d4.Def_MayerNBC
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Sym.Sym2.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Definitions.hex_42.hex_d1.Def_HardSphereNBC
set_option autoImplicit true
open HsVirial
open Set
open Metric
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem HsVirial.integral_hardSphereOmega_eq_sign_mul_abs
    {k d : Nat} [NeZero k] :
    (∫ r : HardSphereConfiguration k d, hardSphereOmega r) =
      (-1 : ℝ) ^ (k - 1) *
        ∫ r : HardSphereConfiguration k d, |hardSphereOmega r| := by sorry
