-- Prove2me | Theorems.hex_c6.hex_1a.Thm_P2M_PositivityTheory_SiegelWeilFormula_KFP_psi_tw__d6ee3d5ce7f2
-- name    : P2M_PositivityTheory_SiegelWeilFormula_KFP_psi_tw__d6ee3d5ce7f2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:02:04.83533+00:00
-- url     : https://prove2.me/theorems/c61af12b-94fe-5a5d-9bfa-8d4daf5cfea4
-- title:
--   P2 M Positivity Theory Siegel Weil Formula KFP psi tw  d6ee3d5ce7f2: P2 M Positivity Theory Siegel Weil Formula KFP psi tw  d6ee3d5ce7f2
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula KFP psi tw  d6ee3d5ce7f2 construction uses the P2 M Positivity Theory Siegel Weil Formula KFP psi tw  d6ee3d5ce7f2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/RealAdelicFockSpace/FrameArchimedeanPairing.lean#L238-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/RealAdelicFockSpace/FrameArchimedeanPairing.lean#L238-L251

import Definitions.hex_bf.hex_f1.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealAdelicFockSpace_FinOneMulEqZeroIff
import Definitions.hex_6e.hex_81.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealAdelicFockSpace_Spf
import Definitions.hex_f7.hex_9d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalWeilOperators_PsiZeroGram
import Definitions.hex_79.hex_25.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_RDIota
import Definitions.hex_a9.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealScalarArchimedeanAdeleSmulMatrixRealPlace
import Definitions.hex_02.hex_d5.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalWeilOperators_StepNB
import Definitions.hex_74.hex_38.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealAdelicFockSpace_FrameArchimedeanPairing
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_73.hex_27.Thm_GlobalTheory_Orb_IsGroupCoord_pi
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
open Psi
variable {d : SD σ}

theorem P2M_PositivityTheory_SiegelWeilFormula_KFP_psi_tw__d6ee3d5ce7f2 (R : RD d) {W : Mx F E d.m d.n} (hW : finOne F • W = 0) (t : ℝ) (X : Mx F E d.m d.n) :
    d.B.ψ (d.tt (d.gram (realAd F t • tw R W) X)) =
      Complex.exp (4 * Real.pi * Complex.I * t * ⟪arc R W, arc R X⟫_ℝ) := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«KFP».«psi_tw'» := P2M_PositivityTheory_SiegelWeilFormula_KFP_psi_tw__d6ee3d5ce7f2
