-- Prove2me | Theorems.hex_c6.hex_e1.Thm_Formalism_InvariantFactorPaths_G7_EDec_subst_hhT
-- name    : Formalism.InvariantFactorPaths.G7.EDec.subst_hhT
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T09:09:44.88299+00:00
-- url     : https://prove2.me/theorems/c6e1b2e2-91b7-44bd-a590-a8cc6ebf8016
-- title:
--   EDec: subst hh T
-- statement:
--   The EDec construction uses the subst hh T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/EDecomp.lean#L238-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/EDecomp.lean#L238-L253

import Mathlib
import Definitions.hex_b9.hex_c5.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_StatementE
import Definitions.hex_8d.hex_4a.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_TheoremSFromKOneOf
import Definitions.hex_05.hex_82.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_EDecomp
import Theorems.hex_e3.hex_27.Thm_Formalism_DworkPowerSeriesWeights_low_subst_of_low
import Theorems.hex_4b.hex_5e.Thm_Formalism_FG_IntegralSubstitution_integral_mul
import Theorems.hex_e0.hex_6b.Thm_Formalism_FG_IntegralSubstitution_integral_one
import Theorems.hex_a6.hex_eb.Thm_Formalism_FG_IntegralSubstitution_integral_pow
import Theorems.hex_db.hex_c9.Thm_Formalism_FG_SolveVAux_low_add
import Theorems.hex_04.hex_a6.Thm_Formalism_FG_SolveVAux_low_mono
import Theorems.hex_c4.hex_56.Thm_Formalism_FG_SolveVAux_low_mul
import Theorems.hex_70.hex_3c.Thm_Formalism_FG_SolveVAux_low_mul_sub
import Theorems.hex_48.hex_08.Thm_Formalism_FG_SolveVAux_low_of_zero
import Theorems.hex_14.hex_21.Thm_Formalism_FG_SolveVAux_low_one_iff
import Theorems.hex_e4.hex_18.Thm_Formalism_FG_SolveVAux_low_pow
import Theorems.hex_45.hex_d9.Thm_Formalism_FG_SolveVAux_low_sub
import Theorems.hex_5d.hex_9b.Thm_Formalism_FG_SolveVAux_low_zero
import Theorems.hex_28.hex_63.Thm_Formalism_InvariantFactorPaths_G7_TwoS_cg_add
import Theorems.hex_c8.hex_b1.Thm_Formalism_InvariantFactorPaths_G7_TwoS_cg_frob_add
import Theorems.hex_c7.hex_29.Thm_Formalism_InvariantFactorPaths_G7_TwoS_cg_frob_sum
import Theorems.hex_86.hex_06.Thm_Formalism_InvariantFactorPaths_G7_TwoS_cg_mul
import Theorems.hex_71.hex_63.Thm_Formalism_InvariantFactorPaths_G7_TwoS_cg_of_eq
import Theorems.hex_bd.hex_b8.Thm_Formalism_InvariantFactorPaths_G7_TwoS_cg_pow
import Theorems.hex_56.hex_99.Thm_Formalism_InvariantFactorPaths_G7_TwoS_cg_refl
import Theorems.hex_59.hex_30.Thm_Formalism_InvariantFactorPaths_G7_TwoS_cg_sum
import Theorems.hex_cc.hex_4d.Thm_Formalism_InvariantFactorPaths_G7_TwoS_cg_symm
import Theorems.hex_85.hex_19.Thm_Formalism_InvariantFactorPaths_G7_TwoS_cg_trans
import Theorems.hex_6b.hex_76.Thm_Formalism_InvariantFactorPaths_G7_TwoS_coeff_sPos
import Theorems.hex_50.hex_75.Thm_Formalism_InvariantFactorPaths_G7_TwoS_integral_C
import Theorems.hex_4f.hex_f6.Thm_Formalism_InvariantFactorPaths_G7_TwoS_integral_X
import Theorems.hex_0f.hex_95.Thm_Formalism_InvariantFactorPaths_G7_TwoS_integral_add
import Theorems.hex_de.hex_ce.Thm_Formalism_InvariantFactorPaths_G7_TwoS_integral_neg
import Theorems.hex_ef.hex_39.Thm_Formalism_InvariantFactorPaths_G7_TwoS_integral_sum
import Theorems.hex_2b.hex_9d.Thm_Formalism_InvariantFactorPaths_G7_TwoS_integral_zero
import Theorems.hex_22.hex_f0.Thm_Formalism_InvariantFactorPaths_G7_TwoS_pinv_nonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Finset
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.G7
open Formalism.DworkPowerSeriesWeights (Integral low_subst_of_low)
open Formalism.FG.SolveVAux (Low low_zero low_mono low_add low_sub low_mul low_pow low_one_iff low_mul_sub
  low_of_zero)
open Formalism.FG.IntegralSubstitution (integral_mul integral_pow integral_one)
open TwoS (Cg cg_refl cg_of_eq cg_symm cg_trans cg_add cg_sum cg_mul cg_pow cg_frob_add cg_frob_sum
  integral_add integral_neg integral_sum integral_C integral_X integral_zero coeff_sPos pinv_nonneg)
open Formalism.InvariantFactorPaths.G7.EDec
variable {K : Type} [Field K] {ν r0 r1 : ℕ}

theorem Formalism.InvariantFactorPaths.G7.EDec.subst_hhT [NeZero ν] (TT : Finset (ZMod (2 * ν))) (ξ : ZMod (2 * ν) → Fin r0 → K) (p E : ℕ)
    (u : ZMod (2 * ν) → K) :
    MvPowerSeries.subst (zSub TT ξ) (hhT (r0 := r0) (r1 := r1) p E u) =
      ∑ s : ZMod (2 * ν), MvPowerSeries.C (u s) * ∑ ab : Fin r0 × Fin r1,
        MvPowerSeries.subst (zSub TT ξ) (sT (K := K) p E s ab) ^ p *
          MvPowerSeries.subst (zSub TT ξ) (sT (K := K) p E (s + 1) ab) := by sorry
