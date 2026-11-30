-- Prove2me | Theorems.hex_cf.hex_65.Thm_N25_fricke_closed_cusp_degree_lower_bound
-- name    : N25.fricke_closed_cusp_degree_lower_bound
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-16T18:56:19.369073+00:00
-- url     : https://prove2.me/theorems/cf654fea-4662-4613-8e74-a96bd00fe0bc
-- title:
--   A width-$25$ rational cusp has degree at least $5$
-- statement:
--   Fix an embedding $\iota:\overline{\mathbb Q}\hookrightarrow\mathbb C$ and the Fricke matrix $W=\begin{pmatrix}0&-1\25&0\end{pmatrix}$. There exists a rational cusp $Q$ such that
--
--   $$\operatorname{ord}_Q(j_{25})=-25\quad\text{and}\quad\deg Q\ge5.$$
--
--   This supplies the lower degree bound for the Fricke closed cusp.
-- source:
--   B. Mazur, Modular curves and the Eisenstein ideal, Publ. IHES 47 (1977); Lean formalization of the order-25 case for this mission. Modules in the MazurProof/Keystone/Tate families are adapted from anthropics/fermats-last-theorem (Apache-2.0) via the xiangyazi24/FLT fork.

import Mathlib
import Definitions.hex_11.hex_d6.Def_N25_SelectedCusps
import Definitions.hex_ec.hex_76.Def_AlgebraicCurve_ConstantFieldPullback
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_97.hex_84.Def_N25_LocalKummerCharacter
import Definitions.hex_c1.hex_33.Def_N25
import Theorems.hex_3f.hex_ed.Thm_ModularCurve_diamondAutHBar_mul_and_diamondAutHBar_one
import Theorems.hex_59.hex_bd.Thm_ValuationSubring_exists_mem_inertiaSubgroupIn_cyclotomicCharacter_eq
import Theorems.hex_b1.hex_46.Thm_ValuationSubring_exists_mem_inertiaSubgroupIn_padicIntegers_localGaloisToGlobal_eq
import Theorems.hex_98.hex_11.Thm_ExtCitation_cycloChar_primeLocalToGlobal_eq_one_of_mem_inertia
import Theorems.hex_31.hex_3b.Thm_ExtCitation_exists_isFrobeniusAt_apply_primeLocalToGlobal
import Theorems.hex_6c.hex_3e.Thm_ValuationSubring_cycloChar_eq_unitOfCoprime_of_isFrobeniusAt
import Theorems.hex_a5.hex_a0.Thm_ExtCitation_liesOverPrime_primeLocalPlace
import Theorems.hex_08.hex_38.Thm_ModularCurve_diamondAutHBar_eq_refl_of_mem_or_neg_mem
import Definitions.hex_8d.hex_52.Def_ModularCurve_X0ModL
import Theorems.hex_7e.hex_38.Thm_ModularCurve_modularFunctionFieldFullC_le_qExpFunctionFieldC_gamma0
import Theorems.hex_fe.hex_66.Thm_ModularCurve_exists_monoidHom_gamma0_algEquiv_qExpFunctionFieldC_gammaH_of_charZero
import Theorems.hex_2f.hex_1b.Thm_ModularCurve_diamondAutHBar_apply_coeffEmb_eq_coeffEmb_ringAut_apply
import Theorems.hex_9f.hex_bf.Thm_ModularCurve_ord_qInftyPlaceBar
import Theorems.hex_3b.hex_f7.Thm_ModularCurve_order_jqModC
import Definitions.hex_e1.hex_84.Def_N25_Endgame
import Theorems.hex_08.hex_a0.Thm_ModularCurve_transcendental_and_finiteDimensional_adjoin_laurentBaseChange_qExpFunctionFieldC_of_coe_eq_jqModC
import Theorems.hex_d1.hex_03.Thm_ModularCurve_finrank_adjoin_jqModC_laurentBaseChange_qExpFunctionFieldC_gammaH_eq_index
import Theorems.hex_10.hex_14.Thm_ModularCurve_natCard_fibres_jqModC_eq_natCard_doubleCoset_of_finrank_eq_index
import Theorems.hex_cf.hex_8e.Thm_AlgebraicCurve_exists_finset_sum_neg_ord_eq_finrank_of_isAlgClosed
import Theorems.hex_6d.hex_a4.Thm_ModularCurve_heckeDiamondInputsHAll
import Theorems.hex_0d.hex_c5.Thm_ModularCurve_exists_algEquiv_xHFunctionFieldBar_slash_fricke_and_galois_smul
import Theorems.hex_1f.hex_4c.Thm_ModularCurve_coe_apply_eq_qExpand_jqModC_of_forall_coeffMap_mul_qExpansion_slash_fricke_eq
import Definitions.hex_c3.hex_f0.Def_ModularCurve_ArithmeticGalois
import Definitions.hex_49.hex_37.Def_AlgebraicCurve_BaseChangeGalois
import Definitions.hex_74.hex_45.Def_ModularCurve_GeometricBaseChange
import Theorems.hex_f0.hex_dd.Thm_AlgebraicCurve_Place_ord_eq_zero_of_isAlgebraic
import Definitions.hex_83.hex_3e.Def_N25_UnitAnalytic
import Theorems.hex_e1.hex_e4.Thm_ModularCurve_JOneES_exists_transcendental_finiteDimensional_qExpFunctionFieldC
import Theorems.hex_e7.hex_ba.Thm_AlgebraicCurve_isCurveOver_of_transcendental_of_perfectField
import Theorems.hex_da.hex_7d.Thm_AlgebraicCurve_essFiniteType_of_transcendental_of_finiteDimensional
import Theorems.hex_09.hex_6b.Thm_ModularCurve_isCurveOver_and_essFiniteType_laurentBaseChange_xHFunctionField
import Theorems.hex_70.hex_42.Thm_AlgebraicCurve_Place_sum_deg_fiberConstants_eq_deg_of_isCurveOver
import Theorems.hex_cb.hex_00.Thm_AlgebraicCurve_Place_ramificationIndex_forgetConstants_eq_one_of_isConstantFieldExtension

set_option autoImplicit false
open AlgebraicCurve ModularCurve
open scoped MatrixGroups
open N25
open N25.Endgame

theorem N25.fricke_closed_cusp_degree_lower_bound (ι : Qbar →+* ℂ) (W : GL (Fin 2) ℝ)
    (hW : (W : Matrix (Fin 2) (Fin 2) ℝ) = !![(0 : ℝ), -1; (25 : ℝ), 0]) :
    ∃ Q : QPlace, IsCusp j25 Q ∧ Q.ord j25 = -25 ∧ 5 ≤ Q.deg := by sorry
