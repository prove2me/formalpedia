-- Prove2me | Theorems.hex_8f.hex_29.Thm_Formalism_L2_KerInert_MMScale_thetaU_smul
-- name    : Formalism.L2.KerInert.MMScale.thetaU_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T03:07:12.405913+00:00
-- url     : https://prove2.me/theorems/8f29fe30-55d8-5f8a-ba50-b5cc83d9b886
-- title:
--   MMScale: theta U smul
-- statement:
--   The MMScale construction uses the theta U smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/MMScale.lean#L26-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/MMScale.lean#L26-L59

import Definitions.hex_a8.hex_5a.Def_Formalism_LocalToGlobal_InertKernelTheory_OneCopyTh1S
import Definitions.hex_e4.hex_74.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_ReBase
import Definitions.hex_dd.hex_44.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OneLetterGaussSharpTranslateHolds
import Definitions.hex_44.hex_fb.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_RenameBlockSingleVariableSeries
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Definitions.hex_af.hex_86.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_SubstSingleVar
import Definitions.hex_c4.hex_42.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_ConstantCoeffInVarEqZero
import Definitions.hex_0d.hex_d3.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_CoeffSubstLgFOfDegreeOne
import Definitions.hex_e0.hex_37.Def_Formalism_LocalToGlobal_Divisibility_JetBounds_JetCounting_ScaledNorms_GcmHostPf
import Definitions.hex_ad.hex_a5.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_MMScale
import Theorems.hex_aa.hex_3a.Thm_Formalism_L2_DIV_C_X_blockFour_smul
import Theorems.hex_c4.hex_9f.Thm_Formalism_L2_DIV_C_X_gcm_alphaQ_scale
import Theorems.hex_6b.hex_8b.Thm_Formalism_L2_DIV_C_X_gcm_dualLat_scale
import Theorems.hex_8c.hex_5c.Thm_Formalism_L2_DIV_C_X_gcm_imgLat_scale
import Theorems.hex_80.hex_8f.Thm_Formalism_L2_DIV_C_X_gcm_kernel4_scale
import Theorems.hex_c7.hex_14.Thm_Formalism_L2_DIV_C_X_gcm_matH_scale
import Theorems.hex_ba.hex_34.Thm_Formalism_L2_DIV_C_X_gcm_mem_map_smul
import Theorems.hex_d4.hex_31.Thm_Formalism_L2_DIV_C_X_gcm_opU_scale
import Theorems.hex_b6.hex_ff.Thm_Formalism_L2_DIV_C_X_gcm_relIdx_map_smul
import Theorems.hex_3e.hex_8e.Thm_Formalism_L2_DIV_C_X_gcm_scalePair_scalePair
import Theorems.hex_fd.hex_8d.Thm_Formalism_L2_DIV_C_X_gcm_stdH_scale
import Theorems.hex_92.hex_10.Thm_Formalism_L2_DIV_C_X_gcm_stdLat_scale
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.KerInert
open Formalism.L2.KerInert.MMScale
open NumberField Formalism.BasicNotions Formalism.L2.Ker Classical
open Formalism.InvariantFactorPaths.G7 (at1)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.H (CmOK cmL matH stdH stdLat blk4 pow4 imgLat relIdx IsIsom IsSelfDual StdData Th alphaQ kernel4 tens4)
open Formalism.L2.DIV.C.X (gcm_mem_map_smul gcm_relIdx_map_smul gcm_opU_scale gcm_alphaQ_scale gcm_dualLat_scale gcm_matH_scale
  blockFour_smul gcm_stdH_scale gcm_stdLat_scale gcm_imgLat_scale gcm_scalePair_scalePair gcm_kernel4_scale)

theorem Formalism.L2.KerInert.MMScale.thetaU_smul {K : Type} [Field K] (ι : ℂ →+* K) {lg : PowerSeries K}
    (hlg : PowerSeries.constantCoeff lg = 0) {n : Type} [Fintype n] [DecidableEq n] (B' : Matrix n n K)
    (s : ℂ) (G : (n → ℂ) → ℂ) (hG : AnalyticAt ℂ G 0) :
    Formalism.L2.Th1.H.thetaU ι lg B' (fun z => G (s • z)) =
      MvPowerSeries.subst (fun i => ∑ j, MvPowerSeries.C (ι s * B' i j) * (at1 j lg : MvPowerSeries n K))
        (MvPowerSeries.map ι (Formalism.L2.Th1.H.taylorMv G)) := by sorry
