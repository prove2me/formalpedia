-- Prove2me | Theorems.hex_c2.hex_de.Thm_HsVirial_abs_integral_hardSphereOmega_eq_integral_abs
-- name    : HsVirial.abs_integral_hardSphereOmega_eq_integral_abs
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:25:31.492035+00:00
-- url     : https://prove2.me/theorems/c2dea5bd-3efb-4136-b3a7-0b0dcf7eb708
-- title:
--   Hs Virial: abs integral hard Sphere Omega eq integral abs
-- statement:
--   The Hs Virial construction uses the abs integral hard Sphere Omega eq integral abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereNBC.lean#L475-L483
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereNBC.lean#L475-L483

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

theorem HsVirial.abs_integral_hardSphereOmega_eq_integral_abs
    {k d : Nat} [NeZero k] :
    |∫ r : HardSphereConfiguration k d, hardSphereOmega r| =
      ∫ r : HardSphereConfiguration k d, |hardSphereOmega r| := by sorry
