-- Prove2me | Theorems.hex_cc.hex_c7.Thm_GlobalTheory_JetRank_topSelf_moving
-- name    : GlobalTheory.JetRank.topSelf_moving
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T17:46:54.352488+00:00
-- url     : https://prove2.me/theorems/ccc7e424-ccd3-5814-a74f-97b939c9315c
-- title:
--   Jet Rank: top Self moving
-- statement:
--   The Jet Rank construction uses the top Self moving property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankComponentWeightInvariance.lean#L411-L437
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankComponentWeightInvariance.lean#L411-L437

import Mathlib
import Definitions.hex_1d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HypothesesX
import Definitions.hex_67.hex_ce.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InterNumDetNonposSplitTorus_5d88468f172fc0c3
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_70.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormNegCmConstantEqAtAllEmbeddings
import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_8e.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CuspIso
import Definitions.hex_e2.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WellChosen
import Definitions.hex_1b.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MeanLogLeOfBounds
import Definitions.hex_68.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WedgeNrmLeOfWedgeNormLe
import Definitions.hex_f5.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHomWeightHomWeight
import Definitions.hex_f3.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemLevEigenIffTransl
import Definitions.hex_23.hex_ec.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LogMeanShares_LogMeanStatements_HSClaim
import Definitions.hex_e7.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenRatios
import Definitions.hex_0c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BadElt
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_55.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeImageBirationalLinearSystemEqSelfInt
import Definitions.hex_36.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NeBotOfNotMem
import Definitions.hex_2e.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricallyConnectedStr
import Definitions.hex_8e.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagSpaceComponentSmoothProjectiveConnected
import Definitions.hex_f6.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AsIdealSpMapClosedPoint
import Definitions.hex_18.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanBdLeSpace
import Definitions.hex_4b.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalFlagNonemptyStatement
import Definitions.hex_90.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormsExtendVanishCompactifiedFlagSpaceStatement
import Definitions.hex_d7.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalIntegralWeightSectionStatement
import Definitions.hex_0f.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefLineBundleWeightGapStatement
import Definitions.hex_21.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrongerPublishedHypothesesImplyStatement
import Definitions.hex_d8.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProportionalPositiveVolumesStatement
import Definitions.hex_a4.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightPrincipalisationBoundStatement
import Definitions.hex_58.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivLeSubMulDiv
import Definitions.hex_c9.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommonRestrIsoTens
import Definitions.hex_75.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralBaseChangeRationalFunctionFieldFiniteVStatement
import Definitions.hex_55.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopologicalKrullDimFieldBaseChangeLeStatement
import Definitions.hex_47.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModificationLineBundleGlobalSectionsDimPullEqStatement
import Definitions.hex_cf.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopSelfIntersectionNefLeCuspFormGrowthStatement
import Definitions.hex_35.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralOrIsEmptyGenericMemberLinearSystemStatement
import Definitions.hex_9f.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankComponentWeightInvariance
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_3c.hex_c1.Thm_Formalism_GradedWeylDivisibility_compDeg
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_d4.hex_e7.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LevelStructureAutomorphisms_ActionLaws_comap
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id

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
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic
open GlobalTheory.ThickeningDetermines (secIdeal)
open scoped TensorProduct
open Limits
open GlobalTheory GlobalTheory.JetRank
open NumberField Formalism.L2.Pj Formalism.BasicNotions GlobalTheory.Vanishing GlobalTheory.Adelic GlobalTheory.CompHS GlobalTheory.HSApp
open GlobalTheory.AllWt (wtOf cuspOn)
open GlobalTheory.FlagMod (FlagCover)
open GlobalTheory.FlagTan (dimFlag)
open GlobalTheory.Vanishing.H0 GlobalTheory.LB GlobalTheory.TangentOrigin
open GlobalTheory.AllWt (secZ exOf)
open GlobalTheory.CompHt (genVal)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {Y : Model Xo c (RingHom.id c.F)} {X : FlagCover Y} {Z : Comp Xo c} {r : ℕ}
  {U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r}

theorem GlobalTheory.JetRank.topSelf_moving (hQ : GlobalTheory.HSCore.Quoted) {u : AllWt.Weight Dw} (M : Modif (str₀ X Z) (U₀ X Z) (dimFlag Dw))
    (Δ : Cartier ((baseId X Z U u).comap M.σ)) (hV : IsVariety₀ X Z) (hD : 1 ≤ dimFlag Dw) (hE : Extends X Z U u)
    (hF : FreeOnOpen X Z U u) (hB : GlobalTheory.DegVal.BirOn U Z (wtOf Dw u 0)) :
    letI := algebraΓOfHom M.str
    IsGenerated Δ.moving ∧ topSelfIntersection c.F Δ.moving (dimFlag Dw) = GlobalTheory.CompHt.compDeg U Z (wtOf Dw u 0) := by sorry
