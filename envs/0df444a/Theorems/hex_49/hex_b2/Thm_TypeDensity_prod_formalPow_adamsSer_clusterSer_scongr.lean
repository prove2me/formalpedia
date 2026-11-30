-- Prove2me | Theorems.hex_49.hex_b2.Thm_TypeDensity_prod_formalPow_adamsSer_clusterSer_scongr
-- name    : TypeDensity.prod_formalPow_adamsSer_clusterSer_scongr
-- status  : Proved
-- author  : @asving
-- created : 2026-10-16T14:20:04.724256+00:00
-- url     : https://prove2.me/theorems/49b23b49-455d-49ea-8479-9ff7cba6e76a
-- title:
--   Truncated product expansion of `Π_{m=1}^n ψ_m(B_a)^{C_m}` as a sum over exponent families `K i r`, obtained by multiplying the expansions of `formalPow_adamsSer_clusterSer_scongr`.
-- statement:
--   This gives the truncated product expansion of `Π_{m=1}^n ψ_m(B_a)^{C_m}` as a sum over exponent families `K i r`, obtained by multiplying the expansions of `formalPow_adamsSer_clusterSer_scongr`.
-- source:
--   TypeDensity/Reciprocity/Plethysm.lean#L394-L421

import Definitions.hex_39.hex_61.Def_TypeDensity_Basic
import Definitions.hex_19.hex_2c.Def_TypeDensity_Formula_LawAlgebra
import Definitions.hex_1c.hex_e9.Def_TypeDensity_Formula_StateCombinatorics
import Definitions.hex_e5.hex_23.Def_TypeDensity_Reciprocity_Defs
import Definitions.hex_8d.hex_8f.Def_TypeDensity_Reciprocity_Quantum
import Theorems.hex_51.hex_5e.Thm_TypeDensity_constantCoeff_adamsSer
import Theorems.hex_8a.hex_e2.Thm_TypeDensity_adamsSer_clusterSer_sub_one_scongr
import Theorems.hex_78.hex_fb.Thm_TypeDensity_sum_C_mul_X_pow_pow
import Theorems.hex_03.hex_3f.Thm_TypeDensity_coeff_formalPow
import Theorems.hex_b4.hex_54.Thm_TypeDensity_scalar_eq_algebraMap
import Theorems.hex_6b.hex_47.Thm_TypeDensity_rat_smul_eq_scalar_mul
import Theorems.hex_2e.hex_85.Thm_TypeDensity_SCongr_of_eq
import Theorems.hex_f2.hex_74.Thm_TypeDensity_SCongr_trans
import Theorems.hex_07.hex_84.Thm_TypeDensity_SCongr_mul
import Theorems.hex_7c.hex_6b.Thm_TypeDensity_SCongr_pow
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

theorem TypeDensity.prod_formalPow_adamsSer_clusterSer_scongr (ε : ℤ) (a n : ℕ) :
    SCongr n (∏ m ∈ Finset.Icc 1 n, formalPow (availablePoints ε m).rational
        (adamsSer m (clusterSer a))) (∑ K : Fin n → Fin n → Fin (n + 1),
        PowerSeries.C (scalar (∏ i : Fin n, ((∏ j ∈ Finset.range (∑ r : Fin n, (K i r).val),
        ((availablePoints ε (i.val + 1)).rational - RatFunc.C (j : ℚ))) *
        RatFunc.C ((∏ r : Fin n, ((Nat.factorial (K i r).val : ℕ) : ℚ))⁻¹)))) *
        (PowerSeries.C (∏ i : Fin n, ∏ r : Fin n, (adamsCoef (i.val + 1)
        (lawCoef (stateLaw (State.single a (r.val + 1))))) ^ (K i r).val) *
        (PowerSeries.X : Ser) ^ (∑ i : Fin n, (i.val + 1) * ∑ r : Fin n, (r.val + 1) *
        (K i r).val))) := by sorry
