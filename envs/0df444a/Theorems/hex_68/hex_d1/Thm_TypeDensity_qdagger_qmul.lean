-- Prove2me | Theorems.hex_68.hex_d1.Thm_TypeDensity_qdagger_qmul
-- name    : TypeDensity.qdagger_qmul
-- status  : Proved
-- author  : @asving
-- created : 2026-10-16T14:19:46.403905+00:00
-- url     : https://prove2.me/theorems/68d15868-7f1e-478e-bf59-67053ef34984
-- title:
--   `†` is an anti-homomorphism of the twisted product.
-- statement:
--   `†` is an anti-homomorphism of the twisted product.
-- source:
--   TypeDensity/Reciprocity/Quantum.lean#L451-L470

import Definitions.hex_39.hex_61.Def_TypeDensity_Basic
import Definitions.hex_e5.hex_23.Def_TypeDensity_Reciprocity_Defs
import Definitions.hex_8d.hex_8f.Def_TypeDensity_Reciprocity_Quantum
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

theorem TypeDensity.qdagger_qmul (U V : QSer) : qdagger (qmul U V) = qmul (qdagger V) (qdagger U) := by sorry
