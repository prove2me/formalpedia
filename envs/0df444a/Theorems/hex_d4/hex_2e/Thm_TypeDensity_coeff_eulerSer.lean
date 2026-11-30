-- Prove2me | Theorems.hex_d4.hex_2e.Thm_TypeDensity_coeff_eulerSer
-- name    : TypeDensity.coeff_eulerSer
-- status  : Proved
-- author  : @asving
-- created : 2026-10-16T14:52:56.040149+00:00
-- url     : https://prove2.me/theorems/d42eb3bf-e372-4064-903f-4c9b6b13d0be
-- title:
--   The `n`-th coefficient of the Euler transform `eulerSer ε a` is the pattern sum `patternSum ε a n n`.
-- statement:
--   The `n`-th coefficient of the Euler transform `eulerSer ε a` is the pattern sum `patternSum ε a n n`.
-- source:
--   TypeDensity/Reciprocity/Patterns.lean#L696-L702

import Definitions.hex_39.hex_61.Def_TypeDensity_Basic
import Definitions.hex_19.hex_2c.Def_TypeDensity_Formula_LawAlgebra
import Definitions.hex_1c.hex_e9.Def_TypeDensity_Formula_StateCombinatorics
import Definitions.hex_e5.hex_23.Def_TypeDensity_Reciprocity_Defs
import Definitions.hex_8d.hex_8f.Def_TypeDensity_Reciprocity_Quantum
import Definitions.hex_a9.hex_c3.Def_TypeDensity_Reciprocity_Patterns
import Theorems.hex_28.hex_dc.Thm_TypeDensity_adamsRat_X
import Theorems.hex_fb.hex_f8.Thm_TypeDensity_coeff_adamsSer
import Theorems.hex_51.hex_5e.Thm_TypeDensity_constantCoeff_adamsSer
import Theorems.hex_1f.hex_68.Thm_TypeDensity_expSer_zero
import Theorems.hex_26.hex_82.Thm_TypeDensity_constantCoeff_logSer
import Theorems.hex_ea.hex_f4.Thm_TypeDensity_expSer_add
import Theorems.hex_49.hex_b2.Thm_TypeDensity_prod_formalPow_adamsSer_clusterSer_scongr
import Theorems.hex_cb.hex_aa.Thm_TypeDensity_Expr_wf_pow
import Theorems.hex_aa.hex_29.Thm_TypeDensity_Expr_rational_add
import Theorems.hex_35.hex_86.Thm_TypeDensity_Expr_rational_mul
import Theorems.hex_fe.hex_51.Thm_TypeDensity_Expr_rational_const
import Theorems.hex_6a.hex_7e.Thm_TypeDensity_Expr_rational_var
import Theorems.hex_e0.hex_63.Thm_TypeDensity_Expr_rational_sum
import Theorems.hex_5d.hex_03.Thm_TypeDensity_Expr_rational_pow
import Theorems.hex_14.hex_b6.Thm_TypeDensity_coeff_euler_families_eq_patternSum
import Theorems.hex_77.hex_a5.Thm_TypeDensity_adamsCoef_scalar
import Theorems.hex_7e.hex_51.Thm_TypeDensity_adamsCoef_adamsCoef
import Theorems.hex_c4.hex_59.Thm_TypeDensity_scalar_mul
import Theorems.hex_b4.hex_54.Thm_TypeDensity_scalar_eq_algebraMap
import Theorems.hex_a3.hex_b1.Thm_TypeDensity_scalar_mul_eq_smul
import Theorems.hex_6b.hex_47.Thm_TypeDensity_rat_smul_eq_scalar_mul
import Theorems.hex_92.hex_5a.Thm_TypeDensity_adamsSer_logSer
import Theorems.hex_81.hex_b2.Thm_TypeDensity_sum_divisors_sum_divisors_div
import Theorems.hex_4d.hex_9c.Thm_TypeDensity_sum_divisors_moebius
import Theorems.hex_24.hex_fb.Thm_TypeDensity_SCongr_expSer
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

theorem TypeDensity.coeff_eulerSer (ε : ℤ) (a n : ℕ) :
    PowerSeries.coeff n (eulerSer ε a) = patternSum ε a n n := by sorry
