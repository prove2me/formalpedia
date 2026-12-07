-- Prove2me | Theorems.hex_bd.hex_0f.Thm_GlobalTheory_KerConjRow_jetOp_transport
-- name    : GlobalTheory.KerConjRow.jetOp_transport
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:42:41.086607+00:00
-- url     : https://prove2.me/theorems/bd0fb66f-7694-5315-9e9f-5b4e9dc099be
-- title:
--   Ker Conj Row: jet Op transport
-- statement:
--   The Ker Conj Row construction uses the jet Op transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateRowBoundOfDictionary.lean#L31-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateRowBoundOfDictionary.lean#L31-L45

import Mathlib
import Definitions.hex_de.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NrmOneNonneg
import Definitions.hex_8d.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairIntAt
import Definitions.hex_e0.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussianGrowthConjTorsionTranslatesVacuum
import Definitions.hex_58.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstJetOperatorNormCauchyBound
import Definitions.hex_de.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyParameterSizesTestChoices
import Definitions.hex_2e.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatWDualWtOfLe
import Definitions.hex_28.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteKernelNodeRankLeTotalRank
import Definitions.hex_e0.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbeddingsCurveFieldAboveFiniteNonempty
import Definitions.hex_59.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockVacEqJets
import Definitions.hex_1c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightBelow
import Definitions.hex_37.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TaylorConjugateTangentSpacePadZeroColumns
import Definitions.hex_46.hex_52.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BlockActionDiagonalCoefficientSpaceSmul
import Definitions.hex_d3.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaJetMapWeightedTableScale
import Definitions.hex_49.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_BlockShape
import Definitions.hex_16.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateRowBoundOfDictionary
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim GlobalTheory.TestLat
open Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.SumSize GlobalTheory.KerConjMean
noncomputable section
open GlobalTheory GlobalTheory.KerConjRow
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.Ker

theorem GlobalTheory.KerConjRow.jetOp_transport {K M : Type} [Field K] [Field M] {ι : Type} [Fintype ι] {a b : ℕ} (lam : ι → DomWeight a)
    (lam' : ι → DomWeight b) (n : ι → ℕ) (hJ : JetInVV ℂ lam lam' n) (i : K →+* M) (e ψ : M →+* ℂ) (J : (DVar ι a b →₀ ℕ) → M)
    (u : VV K lam) (w : VV K lam')
    (h : jetOp lam lam' (fun m => e (J m)) n (GlobalTheory.CoefModel.mapVV (e.comp i) lam u) = GlobalTheory.CoefModel.mapVV (e.comp i) lam' w) :
    GlobalTheory.CoefModel.mapVV (ψ.comp i) lam' w = jetOp lam lam' (fun m => ψ (J m)) n (GlobalTheory.CoefModel.mapVV (ψ.comp i) lam u) := by sorry
