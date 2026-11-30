-- Prove2me | Theorems.hex_d0.hex_ff.Thm_TypeDensity_pPow_pPow
-- name    : TypeDensity.pPow_pPow
-- status  : Proved
-- author  : @asving
-- created : 2026-10-16T14:52:59.173495+00:00
-- url     : https://prove2.me/theorems/d0ff3160-e808-4f73-bd92-3f6ebc25a174
-- title:
--   `P_w ∘ P_z = P_{wz}`.
-- statement:
--   `P_w ∘ P_z = P_{wz}`.
-- source:
--   TypeDensity/Reciprocity/Plethysm.lean#L452-L455

import Definitions.hex_39.hex_61.Def_TypeDensity_Basic
import Definitions.hex_19.hex_2c.Def_TypeDensity_Formula_LawAlgebra
import Definitions.hex_1c.hex_e9.Def_TypeDensity_Formula_StateCombinatorics
import Definitions.hex_e5.hex_23.Def_TypeDensity_Reciprocity_Defs
import Definitions.hex_8d.hex_8f.Def_TypeDensity_Reciprocity_Quantum
import Theorems.hex_0d.hex_f3.Thm_TypeDensity_logSer_expSer
import Theorems.hex_c4.hex_59.Thm_TypeDensity_scalar_mul
import Theorems.hex_79.hex_22.Thm_TypeDensity_moebiusSum_plethSum
import Theorems.hex_df.hex_bf.Thm_TypeDensity_constantCoeff_plethSum
import Theorems.hex_00.hex_2a.Thm_TypeDensity_constantCoeff_moebiusSum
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

theorem TypeDensity.pPow_pPow (w z : RatFunc ℚ) (g : Ser) : pPow w (pPow z g) = pPow (w * z) g := by sorry
