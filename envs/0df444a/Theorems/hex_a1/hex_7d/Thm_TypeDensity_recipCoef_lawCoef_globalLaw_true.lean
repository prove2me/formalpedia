-- Prove2me | Theorems.hex_a1.hex_7d.Thm_TypeDensity_recipCoef_lawCoef_globalLaw_true
-- name    : TypeDensity.recipCoef_lawCoef_globalLaw_true
-- status  : Proved
-- author  : @asving
-- created : 2026-10-16T15:55:58.718244+00:00
-- url     : https://prove2.me/theorems/a17dfe8a-4d5b-470a-9e63-a9942262c5bc
-- title:
--   **Projective self-reciprocity.** The normalised global projective law `R_n` is invariant under reciprocal substitution: `R_n(1/q) = R_n(q)` as elements of `Coef`.
-- statement:
--   **Projective self-reciprocity.** The normalised global projective law `R_n` is invariant under reciprocal substitution: `R_n(1/q) = R_n(q)` as elements of `Coef`.
-- source:
--   TypeDensity/Reciprocity/Main.lean#L236-L276

import Definitions.hex_39.hex_61.Def_TypeDensity_Basic
import Definitions.hex_19.hex_2c.Def_TypeDensity_Formula_LawAlgebra
import Definitions.hex_1c.hex_e9.Def_TypeDensity_Formula_StateCombinatorics
import Definitions.hex_e5.hex_23.Def_TypeDensity_Reciprocity_Defs
import Definitions.hex_8d.hex_8f.Def_TypeDensity_Reciprocity_Quantum
import Definitions.hex_a9.hex_c3.Def_TypeDensity_Reciprocity_Patterns
import Theorems.hex_41.hex_f9.Thm_TypeDensity_recipRat_X
import Theorems.hex_5e.hex_84.Thm_TypeDensity_cluster_reciprocity
import Theorems.hex_b5.hex_b4.Thm_TypeDensity_lawCoef_globalLaw_true
import Theorems.hex_d4.hex_2e.Thm_TypeDensity_coeff_eulerSer
import Theorems.hex_a3.hex_04.Thm_TypeDensity_constantCoeff_pPow
import Theorems.hex_d0.hex_ff.Thm_TypeDensity_pPow_pPow
import Theorems.hex_cc.hex_f1.Thm_TypeDensity_constantCoeff_clusterSer
import Theorems.hex_dc.hex_cb.Thm_TypeDensity_recipCoef_scalar
import Theorems.hex_c4.hex_59.Thm_TypeDensity_scalar_mul
import Theorems.hex_58.hex_72.Thm_TypeDensity_scalar_one
import Theorems.hex_55.hex_7d.Thm_TypeDensity_recipRat_projectiveNormalizer
import Theorems.hex_84.hex_d6.Thm_TypeDensity_projectiveNormalizer_rational_ne_zero
import Theorems.hex_e0.hex_96.Thm_TypeDensity_coeff_recipSer
import Theorems.hex_90.hex_4b.Thm_TypeDensity_coeff_codilate
import Theorems.hex_a0.hex_b6.Thm_TypeDensity_codilate_dilate
import Theorems.hex_ab.hex_57.Thm_TypeDensity_codilate_pPow
import Theorems.hex_55.hex_b6.Thm_TypeDensity_recipSer_pPow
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

theorem TypeDensity.recipCoef_lawCoef_globalLaw_true (n : ℕ) :
    recipCoef (lawCoef (globalLaw true n)) = lawCoef (globalLaw true n) := by sorry
