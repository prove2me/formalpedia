-- Prove2me | Theorems.hex_c4.hex_5b.Thm_P2M_PositivityTheory_SiegelWeilFormula_KFP_T_smul__e6bc5870ea33
-- name    : P2M_PositivityTheory_SiegelWeilFormula_KFP_T_smul__e6bc5870ea33
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:13:49.125819+00:00
-- url     : https://prove2.me/theorems/c45b7314-3674-58a7-92a1-b9b2e9ca7864
-- title:
--   P2 M Positivity Theory Siegel Weil Formula KFP T smul  e6bc5870ea33: P2 M Positivity Theory Siegel Weil Formula KFP T smul  e6bc5870ea33
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula KFP T smul  e6bc5870ea33 construction uses the P2 M Positivity Theory Siegel Weil Formula KFP T smul  e6bc5870ea33 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/RealAdelicFockSpace/LrhoPf.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/RealAdelicFockSpace/LrhoPf.lean#L25-L26

import Definitions.hex_6e.hex_81.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealAdelicFockSpace_Spf
import Definitions.hex_c4.hex_0e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaParabolic_LRhoOm
import Definitions.hex_91.hex_b3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_THeis
import Definitions.hex_33.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzMemL2
import Definitions.hex_31.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerPreservesAdelicSchwartz
import Definitions.hex_6d.hex_fe.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealAdelicFockSpace_LrhoPf
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix SchwartzMap Classical InnerProductSpace
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KFP
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d : SD σ}

theorem P2M_PositivityTheory_SiegelWeilFormula_KFP_T_smul__e6bc5870ea33 (c : ℂ) (φ : d.Fn) (X : Mx F E d.m d.n) : d.T (c • φ) X = c * d.T φ X := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«KFP».«T_smul'» := P2M_PositivityTheory_SiegelWeilFormula_KFP_T_smul__e6bc5870ea33
