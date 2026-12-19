-- Prove2me | Theorems.hex_aa.hex_dd.Thm_GlobalTheory_CompanionTheory_Ar_Num_QuotAdd_main
-- name    : GlobalTheory.CompanionTheory.Ar.Num.QuotAdd.main
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T05:07:56.378697+00:00
-- url     : https://prove2.me/theorems/aadd368d-bffc-57ac-bf56-638a59282a77
-- title:
--   Quot Add: main
-- statement:
--   The Quot Add construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ChartBundleExtensionIntersection.lean#L15-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ChartBundleExtensionIntersection.lean#L15-L30

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_bf.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChartBundleExtensionComparisonStatement
import Definitions.hex_ce.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChartBundleIntersectionSymmetryStatement
import Definitions.hex_69.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DvrBundleStatementAStatement
import Definitions.hex_91.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChartBundleExtensionIntersection
import Theorems.hex_13.hex_ce.Thm_GlobalTheory_CompanionTheory_Ar_BundleOps_main
import Theorems.hex_e1.hex_83.Thm_GlobalTheory_CompanionTheory_Ar_CkPullBirat_main
import Theorems.hex_e5.hex_e0.Thm_GlobalTheory_CompanionTheory_Ar_CommonFlag_main
import Theorems.hex_11.hex_6b.Thm_GlobalTheory_CompanionTheory_Ar_FlagPairOfFrames_main
import Theorems.hex_7c.hex_7e.Thm_GlobalTheory_CompanionTheory_Ar_Num_BundleOfFamily_main
import Theorems.hex_d3.hex_dd.Thm_GlobalTheory_CompanionTheory_Ar_Num_Cocycle_main
import Theorems.hex_ea.hex_b2.Thm_GlobalTheory_CompanionTheory_Ar_Num_CutClosed_main
import Theorems.hex_56.hex_29.Thm_GlobalTheory_CompanionTheory_Ar_Num_FlagModelJoinLeft_main
import Theorems.hex_43.hex_3c.Thm_GlobalTheory_CompanionTheory_Ar_Num_FlagModelJoinRight_main
import Theorems.hex_f3.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeExt_main
import Theorems.hex_d6.hex_8b.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeKernel_main
import Theorems.hex_6a.hex_53.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeProj_main
import Theorems.hex_02.hex_82.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeSchanuel_main
import Theorems.hex_8e.hex_53.Thm_GlobalTheory_CompanionTheory_Ar_Num_PairNumberPullback_main
import Theorems.hex_e7.hex_fe.Thm_GlobalTheory_CompanionTheory_Ar_Num_PullExists_main
import Theorems.hex_d6.hex_8d.Thm_GlobalTheory_CompanionTheory_Ar_Num_PullFlagFrame_main
import Theorems.hex_18.hex_df.Thm_GlobalTheory_CompanionTheory_Ar_Num_PullFlagPair_main
import Theorems.hex_ad.hex_c3.Thm_GlobalTheory_CompanionTheory_Ar_Num_PullSubQuot_main
import Theorems.hex_db.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_Num_QuotEquivIso_main
import Theorems.hex_08.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_Num_QuotExactMiddle_main
import Theorems.hex_34.hex_8b.Thm_GlobalTheory_CompanionTheory_Ar_Num_QuotIsoCk_main
import Theorems.hex_52.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_Num_SubQuotCk_main
import Theorems.hex_13.hex_23.Thm_GlobalTheory_CompanionTheory_Ar_Num_SubQuotFlags_main
import Theorems.hex_32.hex_8e.Thm_GlobalTheory_CompanionTheory_Ar_RootIndep_main
import Theorems.hex_be.hex_5f.Thm_GlobalTheory_CompanionTheory_ChernFlagPairRootPolynomial_main
import Theorems.hex_d2.hex_dd.Thm_GlobalTheory_CompanionTheory_CommAlg_BlowUpFibre_main
import Theorems.hex_88.hex_e1.Thm_GlobalTheory_CompanionTheory_CommAlg_FlagIndependence_main
import Theorems.hex_a9.hex_d6.Thm_GlobalTheory_CompanionTheory_CommAlg_FlagModelValue_main
import Theorems.hex_21.hex_bf.Thm_GlobalTheory_CompanionTheory_CommAlg_FlagPlainValue_main
import Theorems.hex_7b.hex_ef.Thm_GlobalTheory_CompanionTheory_CommAlg_JoinPullbackAlt_main
import Theorems.hex_fe.hex_54.Thm_P2M_GroundTheory_Heights__Heights_GramPivotProduct_main_cb7868b60e1a
import Theorems.hex_c7.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_main_6557a1457b08
import Theorems.hex_c4.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_Model_SpreadHomSectionsLoc_main_de3e7704d2b0
import Theorems.hex_32.hex_57.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HsymmShiftProof_main_e040666f8a69
import Theorems.hex_01.hex_6b.Thm_PositivityTheory_Xgn_A_pull_line_main
import Theorems.hex_21.hex_5a.Thm_ReciprocityTheory_GeometryOfNumbersTheory_SimplexSum_main
import Theorems.hex_79.hex_78.Thm_UpperTheory_Reformulated_B_Ydb6_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg liftVar fnField ck rootNum SameGeneric LatLE IsPull IsPullBC IsSubQuot QuotIso IsFrobPres FlagModel modelDeg)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.QuotAdd

theorem GlobalTheory.CompanionTheory.Ar.Num.QuotAdd.main : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (Ω : Type) [Field Ω] [Algebra O Ω] (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)] (x : (Σ k, ι k) → Ω) (d N₀ N N₂ : ℕ) (V₀ : Type) [AddCommGroup V₀] [Module Ω V₀] (V : Type) [AddCommGroup V] [Module Ω V] (V₂ : Type) [AddCommGroup V₂] [Module Ω V₂] (A A' : ChartBundle O (mseg x) N₀ V₀) (E E' : ChartBundle O (mseg x) N V) (C C' : ChartBundle O (mseg x) N₂ V₂), GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles.IsModelOver O (mcIdeal O x) d → SameGeneric O x A A' → SameGeneric O x E E' → SameGeneric O x C C' → QuotExact O x A.lat A'.lat E.lat E'.lat C.lat C'.lat → ∀ (k : ℕ), 1 ≤ k → k ≤ d + 1 → ∀ (q : ℕ) (L : Fin q → K → ℤ) (Q : MvPolynomial (Fin q) ℤ), Q.IsHomogeneous (d + 1 - k) → ck O x d N E E' k L Q = ck O x d N₀ A A' k L Q + ck O x d N₂ C C' k L Q := by sorry
