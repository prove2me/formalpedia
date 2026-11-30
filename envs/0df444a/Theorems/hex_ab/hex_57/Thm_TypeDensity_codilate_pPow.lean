-- Prove2me | Theorems.hex_ab.hex_57.Thm_TypeDensity_codilate_pPow
-- name    : TypeDensity.codilate_pPow
-- status  : Proved
-- author  : @asving
-- created : 2026-10-16T14:32:43.540481+00:00
-- url     : https://prove2.me/theorems/ab57fd9e-d09f-4e3e-bc99-38c2403ab687
-- title:
--   The inverse dilation commutes with the plethystic powers `P_w` (for `g(0) = 1`).
-- statement:
--   The inverse dilation commutes with the plethystic powers `P_w` (for `g(0) = 1`).
-- source:
--   TypeDensity/Reciprocity/Quantum.lean#L681-L685

import Definitions.hex_39.hex_61.Def_TypeDensity_Basic
import Definitions.hex_e5.hex_23.Def_TypeDensity_Reciprocity_Defs
import Definitions.hex_8d.hex_8f.Def_TypeDensity_Reciprocity_Quantum
import Theorems.hex_57.hex_eb.Thm_TypeDensity_qpow_zero
import Theorems.hex_90.hex_4b.Thm_TypeDensity_coeff_codilate
import Theorems.hex_a0.hex_b6.Thm_TypeDensity_codilate_dilate
import Theorems.hex_26.hex_25.Thm_TypeDensity_dilate_codilate
import Theorems.hex_14.hex_a2.Thm_TypeDensity_dilate_pPow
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

theorem TypeDensity.codilate_pPow (w : RatFunc ℚ) (g : Ser) (hg : PowerSeries.constantCoeff g = 1) :
    codilate (pPow w g) = pPow w (codilate g) := by sorry
