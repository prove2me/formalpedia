-- Prove2me | Theorems.hex_5e.hex_84.Thm_TypeDensity_cluster_reciprocity
-- name    : TypeDensity.cluster_reciprocity
-- status  : Proved
-- author  : @asving
-- created : 2026-10-16T15:46:05.59511+00:00
-- url     : https://prove2.me/theorems/5e842f4e-ef9d-4e6e-bff0-da22ab87f84c
-- title:
--   **Cluster reciprocity.** For every `a > 0`, the Euler transform `G_a` agrees with the dilated reciprocal cluster series `S(B_aᵛ)` in every degree `≤ n`.
-- statement:
--   **Cluster reciprocity.** For every `a > 0`, the Euler transform `G_a` agrees with the dilated reciprocal cluster series `S(B_aᵛ)` in every degree `≤ n`.
-- source:
--   TypeDensity/Reciprocity/Main.lean#L209-L217

import Definitions.hex_39.hex_61.Def_TypeDensity_Basic
import Definitions.hex_19.hex_2c.Def_TypeDensity_Formula_LawAlgebra
import Definitions.hex_1c.hex_e9.Def_TypeDensity_Formula_StateCombinatorics
import Definitions.hex_e5.hex_23.Def_TypeDensity_Reciprocity_Defs
import Definitions.hex_8d.hex_8f.Def_TypeDensity_Reciprocity_Quantum
import Definitions.hex_a9.hex_c3.Def_TypeDensity_Reciprocity_Patterns
import Theorems.hex_4c.hex_9d.Thm_TypeDensity_QCongr_qact_scongr
import Theorems.hex_36.hex_eb.Thm_TypeDensity_coeff_qact_gaussPhi_of_lt
import Theorems.hex_66.hex_f6.Thm_TypeDensity_qact_qmul
import Theorems.hex_c4.hex_0e.Thm_TypeDensity_qact_qone
import Theorems.hex_58.hex_57.Thm_TypeDensity_qact_sub
import Theorems.hex_6b.hex_e7.Thm_TypeDensity_coeff_clusterSer_eq_coeff_qact
import Theorems.hex_0e.hex_29.Thm_TypeDensity_X_inv_sub_X_zpow_neg_tri_ne_zero
import Theorems.hex_85.hex_94.Thm_TypeDensity_crossingQ_zero_zero
import Theorems.hex_ec.hex_f8.Thm_TypeDensity_crossingQ_symm
import Theorems.hex_38.hex_16.Thm_TypeDensity_qcongr_crossingQ_mul_qdagger
import Theorems.hex_b3.hex_0f.Thm_TypeDensity_cluster_reciprocity_one
import Theorems.hex_88.hex_aa.Thm_TypeDensity_coeff_pPow_sub_of_scongr
import Theorems.hex_3c.hex_a8.Thm_TypeDensity_constantCoeff_eulerSer
import Theorems.hex_38.hex_da.Thm_TypeDensity_coeff_zero_dilate_recipSer_clusterSer
import Theorems.hex_d7.hex_4a.Thm_TypeDensity_clusterSer_eq_pPow
import Theorems.hex_18.hex_a2.Thm_TypeDensity_dilate_recipSer_eulerSer_eq_pPow
import Theorems.hex_07.hex_42.Thm_TypeDensity_recipSer_qact
import Theorems.hex_26.hex_25.Thm_TypeDensity_dilate_codilate
import Theorems.hex_52.hex_92.Thm_TypeDensity_recipSer_gaussPhi
import Theorems.hex_8c.hex_63.Thm_TypeDensity_gaussPhi_dilate
import Theorems.hex_2d.hex_af.Thm_TypeDensity_gaussPhi_sub
import Theorems.hex_4e.hex_21.Thm_TypeDensity_gaussPhi_qactRecip_gaussPhiInv
import Theorems.hex_c4.hex_e9.Thm_TypeDensity_eq_zero_of_scalar_mul_eq_zero
import Theorems.hex_f4.hex_50.Thm_TypeDensity_SCongr_mono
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

theorem TypeDensity.cluster_reciprocity (n a : ℕ) (ha : 0 < a) :
    SCongr n (eulerSer 0 a) (dilate (recipSer (clusterSer a))) := by sorry
