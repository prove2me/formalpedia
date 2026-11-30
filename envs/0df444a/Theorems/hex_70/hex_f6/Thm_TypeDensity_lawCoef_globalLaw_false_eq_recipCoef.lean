-- Prove2me | Theorems.hex_70.hex_f6.Thm_TypeDensity_lawCoef_globalLaw_false_eq_recipCoef
-- name    : TypeDensity.lawCoef_globalLaw_false_eq_recipCoef
-- status  : Proved
-- author  : @asving
-- created : 2026-10-16T15:54:51.217238+00:00
-- url     : https://prove2.me/theorems/70f6b6df-a75f-48c3-bd5f-4bff2f604b55
-- title:
--   **Affine reciprocity.** The global monic law is the reciprocal of the root law: `F_global(q) = F_{S(1;n)}(1/q)` as elements of `Coef`.
-- statement:
--   **Affine reciprocity.** The global monic law is the reciprocal of the root law: `F_global(q) = F_{S(1;n)}(1/q)` as elements of `Coef`.
-- source:
--   TypeDensity/Reciprocity/Main.lean#L221-L234

import Definitions.hex_39.hex_61.Def_TypeDensity_Basic
import Definitions.hex_19.hex_2c.Def_TypeDensity_Formula_LawAlgebra
import Definitions.hex_1c.hex_e9.Def_TypeDensity_Formula_StateCombinatorics
import Definitions.hex_e5.hex_23.Def_TypeDensity_Reciprocity_Defs
import Definitions.hex_8d.hex_8f.Def_TypeDensity_Reciprocity_Quantum
import Definitions.hex_a9.hex_c3.Def_TypeDensity_Reciprocity_Patterns
import Theorems.hex_5e.hex_84.Thm_TypeDensity_cluster_reciprocity
import Theorems.hex_65.hex_49.Thm_TypeDensity_lawCoef_globalLaw_false
import Theorems.hex_d4.hex_2e.Thm_TypeDensity_coeff_eulerSer
import Theorems.hex_a1.hex_5f.Thm_TypeDensity_coeff_succ_clusterSer
import Theorems.hex_5d.hex_07.Thm_TypeDensity_qpow_natCast
import Theorems.hex_a6.hex_ad.Thm_TypeDensity_qpow_neg_mul_qpow
import Theorems.hex_e0.hex_96.Thm_TypeDensity_coeff_recipSer
import Theorems.hex_63.hex_fa.Thm_TypeDensity_coeff_dilate
import Theorems.hex_b3.hex_db.Thm_TypeDensity_scalar_mul_left_cancel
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

theorem TypeDensity.lawCoef_globalLaw_false_eq_recipCoef (n : ℕ) (hn : 0 < n) :
    lawCoef (globalLaw false n) = recipCoef (lawCoef (rootLaw n)) := by sorry
