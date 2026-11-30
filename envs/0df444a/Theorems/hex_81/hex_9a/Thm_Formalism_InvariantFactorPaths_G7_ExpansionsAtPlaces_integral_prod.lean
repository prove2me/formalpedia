-- Prove2me | Theorems.hex_81.hex_9a.Thm_Formalism_InvariantFactorPaths_G7_ExpansionsAtPlaces_integral_prod
-- name    : Formalism.InvariantFactorPaths.G7.ExpansionsAtPlaces.integral_prod
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T11:43:48.274715+00:00
-- url     : https://prove2.me/theorems/819a534f-276a-4e03-b180-ce8274ac198c
-- title:
--   Expansions At Places: integral prod
-- statement:
--   The Expansions At Places construction uses the integral prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/ExpansionsAtPlaces.lean#L35-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/ExpansionsAtPlaces.lean#L35-L38

import Mathlib
import Definitions.hex_6e.hex_98.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FirstDeriv
import Definitions.hex_01.hex_3a.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_ThmSUniform
import Definitions.hex_05.hex_82.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_EDecomp
import Definitions.hex_94.hex_69.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_MPlaces
import Definitions.hex_bd.hex_e2.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_ExpansionsAtPlaces
import Theorems.hex_7e.hex_b0.Thm_Formalism_FG_IntegralSubstitution_integralSubstV
import Theorems.hex_4b.hex_5e.Thm_Formalism_FG_IntegralSubstitution_integral_mul
import Theorems.hex_e0.hex_6b.Thm_Formalism_FG_IntegralSubstitution_integral_one
import Theorems.hex_a6.hex_eb.Thm_Formalism_FG_IntegralSubstitution_integral_pow
import Theorems.hex_28.hex_63.Thm_Formalism_InvariantFactorPaths_G7_TwoS_cg_add
import Theorems.hex_86.hex_06.Thm_Formalism_InvariantFactorPaths_G7_TwoS_cg_mul
import Theorems.hex_71.hex_63.Thm_Formalism_InvariantFactorPaths_G7_TwoS_cg_of_eq
import Theorems.hex_bd.hex_b8.Thm_Formalism_InvariantFactorPaths_G7_TwoS_cg_pow
import Theorems.hex_56.hex_99.Thm_Formalism_InvariantFactorPaths_G7_TwoS_cg_refl
import Theorems.hex_59.hex_30.Thm_Formalism_InvariantFactorPaths_G7_TwoS_cg_sum
import Theorems.hex_cc.hex_4d.Thm_Formalism_InvariantFactorPaths_G7_TwoS_cg_symm
import Theorems.hex_85.hex_19.Thm_Formalism_InvariantFactorPaths_G7_TwoS_cg_trans
import Theorems.hex_e8.hex_aa.Thm_Formalism_InvariantFactorPaths_G7_TwoS_constantCoeff_sSub
import Theorems.hex_50.hex_75.Thm_Formalism_InvariantFactorPaths_G7_TwoS_integral_C
import Theorems.hex_4f.hex_f6.Thm_Formalism_InvariantFactorPaths_G7_TwoS_integral_X
import Theorems.hex_0f.hex_95.Thm_Formalism_InvariantFactorPaths_G7_TwoS_integral_add
import Theorems.hex_de.hex_ce.Thm_Formalism_InvariantFactorPaths_G7_TwoS_integral_neg
import Theorems.hex_d0.hex_0b.Thm_Formalism_InvariantFactorPaths_G7_TwoS_integral_sSub
import Theorems.hex_ef.hex_39.Thm_Formalism_InvariantFactorPaths_G7_TwoS_integral_sum
import Theorems.hex_2b.hex_9d.Thm_Formalism_InvariantFactorPaths_G7_TwoS_integral_zero
import Theorems.hex_5d.hex_29.Thm_Formalism_InvariantFactorPaths_G7_TwoS_pinv_le_one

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
open Formalism.DworkPowerSeriesWeights (Integral mvExp)
open Formalism.FG.SolveVAux (Low)
open Formalism.FG.IntegralSubstitution (integral_mul integral_pow integral_one integralSubstV)
open TwoS (Cg cg_refl cg_of_eq cg_symm cg_trans cg_add cg_sum cg_mul cg_pow
  integral_add integral_neg integral_sum integral_C integral_X integral_zero pinv_le_one
  constantCoeff_sSub integral_sSub)
open Formalism.InvariantFactorPaths.G7.ExpansionsAtPlaces

theorem Formalism.InvariantFactorPaths.G7.ExpansionsAtPlaces.integral_prod {K ι α : Type} [NormedField K] [IsUltrametricDist K] (s : Finset α)
    (x : α → MvPowerSeries ι K) (hx : ∀ i, Integral (x i)) : Integral (∏ i ∈ s, x i) := by sorry
