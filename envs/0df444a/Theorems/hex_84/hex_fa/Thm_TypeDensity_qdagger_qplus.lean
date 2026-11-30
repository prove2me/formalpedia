-- Prove2me | Theorems.hex_84.hex_fa.Thm_TypeDensity_qdagger_qplus
-- name    : TypeDensity.qdagger_qplus
-- status  : Proved
-- author  : @asving
-- created : 2026-10-16T14:20:03.976743+00:00
-- url     : https://prove2.me/theorems/84fa1c21-2708-459b-af8a-dce5bde8006e
-- title:
--   `†` commutes with `ι₊`.
-- statement:
--   `†` commutes with `ι₊`.
-- source:
--   TypeDensity/Reciprocity/Quantum.lean#L482-L488

import Definitions.hex_39.hex_61.Def_TypeDensity_Basic
import Definitions.hex_e5.hex_23.Def_TypeDensity_Reciprocity_Defs
import Definitions.hex_8d.hex_8f.Def_TypeDensity_Reciprocity_Quantum
import Theorems.hex_aa.hex_29.Thm_TypeDensity_two_mul_chooseTwo
import Theorems.hex_1f.hex_85.Thm_TypeDensity_qpow_add
import Theorems.hex_41.hex_f9.Thm_TypeDensity_recipRat_X
import Theorems.hex_dc.hex_cb.Thm_TypeDensity_recipCoef_scalar
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Log
set_option autoImplicit false

open TypeDensity

theorem TypeDensity.qdagger_qplus (U : QSer) : qdagger (qplus U) = qplus (qdagger U) := by sorry
