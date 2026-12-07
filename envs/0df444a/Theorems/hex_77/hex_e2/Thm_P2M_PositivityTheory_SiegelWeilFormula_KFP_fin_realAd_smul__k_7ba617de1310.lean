-- Prove2me | Theorems.hex_77.hex_e2.Thm_P2M_PositivityTheory_SiegelWeilFormula_KFP_fin_realAd_smul__k_7ba617de1310
-- name    : P2M_PositivityTheory_SiegelWeilFormula_KFP_fin_realAd_smul__k_7ba617de1310
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:55:43.020943+00:00
-- url     : https://prove2.me/theorems/77e24804-41f2-5b0c-80a7-e58219765ed3
-- title:
--   P2 M Positivity Theory Siegel Weil Formula KFP fin real Ad smul  k 7ba617de1310: P2 M Positivity Theory Siegel Weil Formula KFP fin real Ad smul  k 7ba617de1310
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula KFP fin real Ad smul  k 7ba617de1310 construction uses the P2 M Positivity Theory Siegel Weil Formula KFP fin real Ad smul  k 7ba617de1310 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/ThetaKernels/SiegelWeilKfpArcPf.lean#L71-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/ThetaKernels/SiegelWeilKfpArcPf.lean#L71-L72

import Definitions.hex_0e.hex_38.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealAdelicFockSpace_FinRealAdSmul
import Definitions.hex_98.hex_4e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_SplitStab
import Definitions.hex_28.hex_ef.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_IsLatRepL
import Definitions.hex_d2.hex_79.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilDatumProperties
import Definitions.hex_dc.hex_1c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilKfpDefs
import Definitions.hex_3b.hex_fb.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilKfpArcPf
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open scoped TensorProduct NNReal Matrix SchwartzMap Classical InnerProductSpace
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KFP
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d : _root_.PositivityTheory.SiegelWeilFormula.SD_k σ}

theorem P2M_PositivityTheory_SiegelWeilFormula_KFP_fin_realAd_smul__k_7ba617de1310 {Z : Mx F E d.m d.n} (hZ : finOne F • Z = 0) (t : ℝ) : finOne F • (realAd F t • Z) = 0 := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«KFP».«fin_realAd_smul'_k» := P2M_PositivityTheory_SiegelWeilFormula_KFP_fin_realAd_smul__k_7ba617de1310
