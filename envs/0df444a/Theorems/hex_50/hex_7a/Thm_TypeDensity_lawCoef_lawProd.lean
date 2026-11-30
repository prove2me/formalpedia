-- Prove2me | Theorems.hex_50.hex_7a.Thm_TypeDensity_lawCoef_lawProd
-- name    : TypeDensity.lawCoef_lawProd
-- status  : Proved
-- author  : @asving
-- created : 2026-10-16T14:19:49.941994+00:00
-- url     : https://prove2.me/theorems/507a6c2a-0eac-4eba-b31b-440e43fa3430
-- title:
--   `lawCoef` is multiplicative on finite products `lawProd`.
-- statement:
--   `lawCoef` is multiplicative on finite products `lawProd`.
-- source:
--   TypeDensity/Reciprocity/Plethysm.lean#L867-L869

import Definitions.hex_39.hex_61.Def_TypeDensity_Basic
import Definitions.hex_19.hex_2c.Def_TypeDensity_Formula_LawAlgebra
import Definitions.hex_1c.hex_e9.Def_TypeDensity_Formula_StateCombinatorics
import Definitions.hex_e5.hex_23.Def_TypeDensity_Reciprocity_Defs
import Definitions.hex_8d.hex_8f.Def_TypeDensity_Reciprocity_Quantum
import Theorems.hex_3c.hex_34.Thm_TypeDensity_lawInterp_lawProd
import Theorems.hex_35.hex_86.Thm_TypeDensity_Expr_rational_mul
import Theorems.hex_fe.hex_51.Thm_TypeDensity_Expr_rational_const
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Log
set_option autoImplicit false

open TypeDensity

theorem TypeDensity.lawCoef_lawProd (Ls : List Law) : lawCoef (lawProd Ls) = (Ls.map lawCoef).prod := by sorry
