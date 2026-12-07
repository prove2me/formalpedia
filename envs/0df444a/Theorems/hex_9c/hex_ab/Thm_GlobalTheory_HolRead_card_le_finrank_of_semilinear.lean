-- Prove2me | Theorems.hex_9c.hex_ab.Thm_GlobalTheory_HolRead_card_le_finrank_of_semilinear
-- name    : GlobalTheory.HolRead.card_le_finrank_of_semilinear
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:42:35.092527+00:00
-- url     : https://prove2.me/theorems/9cab0d0d-2867-5ddd-932a-5e4accab9816
-- title:
--   Hol Read: card le finrank of semilinear
-- statement:
--   The Hol Read construction uses the card le finrank of semilinear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReadingsIndependentAndSpan.lean#L30-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReadingsIndependentAndSpan.lean#L30-L45

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdelicLinearIndependent
import Definitions.hex_3d.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_UnfoldingConstantTermsAgreeAtGoodEmbeddings
import Definitions.hex_1d.hex_96.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_GamAtOfLawsJ
import Definitions.hex_90.hex_72.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_BddSecCuspCongr
import Definitions.hex_dc.hex_17.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CuspFDOfCuspFiniteClaim
import Definitions.hex_92.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ChartIndependenceUnconditional
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_36.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothReal
import Definitions.hex_13.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseDictionaryExistsGoodEmbeddingStatement
import Definitions.hex_58.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterExpansionWeightCompatStatement
import Definitions.hex_90.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanCharacterDetPowerStatement
import Definitions.hex_05.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelCharacterTrivialOnSubgroupStatement
import Definitions.hex_68.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LastWeightPositiveStatement
import Definitions.hex_bf.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelCharacterTrivialOnLevelStatement
import Definitions.hex_30.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightLabelAtUnfoldingStatement
import Definitions.hex_1a.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicExtremalNegativeFirstStatement
import Definitions.hex_a7.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiholomorphicExtremalNegativeFirstStatement
import Definitions.hex_76.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodEmbeddingLabelIffStatement
import Definitions.hex_e4.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadingsIndependentAndSpan
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolRead
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolRead

theorem GlobalTheory.HolRead.card_le_finrank_of_semilinear {K C Y : Type} [Field K] [AddCommGroup C] [Module K C] [FiniteDimensional K C]
    [AddCommGroup Y] [Module ℂ Y] {σ : K →+* ℂ} (j : C →ₛₗ[σ] Y) {m : ℕ} (f : Fin m → Y) (hf : LinearIndependent ℂ f)
    (hm : ∀ k, f k ∈ Submodule.span ℂ (Set.range j)) : m ≤ Module.finrank K C := by sorry
