-- Prove2me | Theorems.hex_6b.hex_e7.Thm_TypeDensity_coeff_clusterSer_eq_coeff_qact
-- name    : TypeDensity.coeff_clusterSer_eq_coeff_qact
-- status  : Proved
-- author  : @asving
-- created : 2026-10-16T15:32:12.042194+00:00
-- url     : https://prove2.me/theorems/6be77d5c-1ffb-4942-83b9-769ec12cb1f1
-- title:
--   **Operator equation.** The cluster series is obtained from its Euler transform by the Gaussian twist and the contact representation: `B_a = ρ(U_{a,a}) Φ(G_a)`, coefficientwise.
-- statement:
--   **Operator equation.** The cluster series is obtained from its Euler transform by the Gaussian twist and the contact representation: `B_a = ρ(U_{a,a}) Φ(G_a)`, coefficientwise.
-- source:
--   TypeDensity/Reciprocity/Main.lean#L92-L141

import Definitions.hex_39.hex_61.Def_TypeDensity_Basic
import Definitions.hex_19.hex_2c.Def_TypeDensity_Formula_LawAlgebra
import Definitions.hex_1c.hex_e9.Def_TypeDensity_Formula_StateCombinatorics
import Definitions.hex_e5.hex_23.Def_TypeDensity_Reciprocity_Defs
import Definitions.hex_8d.hex_8f.Def_TypeDensity_Reciprocity_Quantum
import Definitions.hex_a9.hex_c3.Def_TypeDensity_Reciprocity_Patterns
import Theorems.hex_91.hex_cf.Thm_TypeDensity_state_law_unfold
import Theorems.hex_06.hex_f2.Thm_TypeDensity_patternSum_eq_of_le
import Theorems.hex_6c.hex_2b.Thm_TypeDensity_sum_patterns_scalar_mul_eq_patternSum
import Theorems.hex_4d.hex_de.Thm_TypeDensity_lawCoef_single_term
import Theorems.hex_d5.hex_ab.Thm_TypeDensity_rational_divisorProbability_single
import Theorems.hex_a8.hex_ac.Thm_TypeDensity_rational_returnWeight
import Theorems.hex_8b.hex_3d.Thm_TypeDensity_one_sub_rational_returnWeight_ne_zero
import Theorems.hex_d4.hex_2e.Thm_TypeDensity_coeff_eulerSer
import Theorems.hex_3d.hex_e1.Thm_TypeDensity_coeff_one_eulerSer_zero
import Theorems.hex_d4.hex_cf.Thm_TypeDensity_coeff_qact_crossingQ_gaussPhi_eulerSer
import Theorems.hex_3c.hex_b4.Thm_TypeDensity_lawCoef_single_self_term
import Theorems.hex_9c.hex_fe.Thm_TypeDensity_sum_allowedPatterns_single
import Theorems.hex_bb.hex_51.Thm_TypeDensity_exists_unique_selfPattern_single
import Theorems.hex_4d.hex_28.Thm_TypeDensity_wf_returnWeight
import Theorems.hex_e5.hex_3b.Thm_TypeDensity_Expr_rational_inv
import Theorems.hex_fe.hex_51.Thm_TypeDensity_Expr_rational_const
import Theorems.hex_ae.hex_bd.Thm_TypeDensity_lawCoef_nil
import Theorems.hex_46.hex_54.Thm_TypeDensity_lawCoef_lawScale
import Theorems.hex_e1.hex_35.Thm_TypeDensity_lawCoef_flatMap
import Theorems.hex_d6.hex_02.Thm_TypeDensity_coeff_zero_clusterSer
import Theorems.hex_a1.hex_5f.Thm_TypeDensity_coeff_succ_clusterSer
import Theorems.hex_9f.hex_26.Thm_TypeDensity_coeff_one_clusterSer
import Theorems.hex_ba.hex_90.Thm_TypeDensity_Expr_rational_sub
import Theorems.hex_b4.hex_54.Thm_TypeDensity_scalar_eq_algebraMap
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

theorem TypeDensity.coeff_clusterSer_eq_coeff_qact (a n : ℕ) (ha : 0 < a) :
    PowerSeries.coeff n (clusterSer a) =
      PowerSeries.coeff n (qact (crossingQ a a) (gaussPhi (eulerSer 0 a))) := by sorry
