-- Prove2me | Theorems.hex_4c.hex_75.Thm_GlobalTheory_ShareOn_archOne_congr
-- name    : GlobalTheory.ShareOn.archOne_congr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:45:08.155124+00:00
-- url     : https://prove2.me/theorems/4c75ad87-da06-56e2-9eff-2fbbb8802bd7
-- title:
--   Share On: arch One congr
-- statement:
--   The Share On construction uses the arch One congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RunWeightArch.lean#L34-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RunWeightArch.lean#L34-L42

import Mathlib
import Definitions.hex_c3.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsArchOne
import Definitions.hex_a1.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RunModel
import Definitions.hex_49.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ThetaArchimedeanDataIndefiniteModels
import Definitions.hex_ae.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsAdmissibleThetaLatticeGenerators
import Definitions.hex_7f.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ExistsScalarWeightAuxiliaryFormOfRunConditions
import Definitions.hex_43.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IndexBoundJoin
import Definitions.hex_e8.hex_02.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsAlgIndependentCoeffsFlatDatum
import Definitions.hex_fa.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RunWeightDom
import Definitions.hex_42.hex_89.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ValAtAlgebraMap
import Definitions.hex_da.hex_40.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_CuspFormBasisSharesDefiniteLiftIndex
import Definitions.hex_17.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsThresholdRunHolds
import Definitions.hex_41.hex_48.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPageRunRecordSubFour
import Definitions.hex_a2.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RunNumericalConditionsOfIndexBoundBeyondThreshol
import Definitions.hex_5a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ParametersOkOfLaws
import Definitions.hex_03.hex_21.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FieldSmallIffOpo
import Definitions.hex_3f.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsRec
import Definitions.hex_a5.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RunNumericalConditionsHoldAlongFamilyStatement
import Definitions.hex_61.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RunWeightArch
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_fa.hex_47.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hX
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_dc.hex_e6.Thm_GlobalTheory_AnValPh1_hX
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.RunIn GlobalTheory.Shares GlobalTheory.IndefiniteRowSideFullHecke.FrameWeightGapBounds
open GlobalTheory.RunJoin
open GlobalTheory GlobalTheory.ShareOn
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.ShareOn.archOne_congr {X X' : Data E r} (hX : X = X') {L Fp : Wt X.Ψ r} {L' Fp' : Wt X'.Ψ r} {T : ℕ}
    (hL : ∀ τ (h1 : τ ∈ X.Ψ) (h2 : τ ∈ X'.Ψ) a, L ⟨τ, h1⟩ a = L' ⟨τ, h2⟩ a)
    (hF : ∀ τ (h1 : τ ∈ X.Ψ) (h2 : τ ∈ X'.Ψ) a, Fp ⟨τ, h1⟩ a = Fp' ⟨τ, h2⟩ a) (h : ArchOne X' L' Fp' T) :
    ArchOne X L Fp T := by sorry
