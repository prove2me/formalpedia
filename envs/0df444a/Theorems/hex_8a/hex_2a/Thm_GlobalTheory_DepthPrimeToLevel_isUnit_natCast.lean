-- Prove2me | Theorems.hex_8a.hex_2a.Thm_GlobalTheory_DepthPrimeToLevel_isUnit_natCast
-- name    : GlobalTheory.DepthPrimeToLevel.isUnit_natCast
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T12:14:01.189346+00:00
-- url     : https://prove2.me/theorems/8a2a50e5-d569-56f0-9b82-d3a0ee577cf0
-- title:
--   Depth Prime To Level: is Unit nat Cast
-- statement:
--   The Depth Prime To Level construction uses the is Unit nat Cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ThetaLatticeDepthLeAtPlacesPrimeToLevel.lean#L36-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ThetaLatticeDepthLeAtPlacesPrimeToLevel.lean#L36-L57

import Mathlib
import Definitions.hex_69.hex_17.Def_Development_AbelianVarietyTheory_Definitions_Jets_ExistsSecTieFOfTies
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_7b.hex_0c.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_H1algDefStatement
import Definitions.hex_e7.hex_49.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_RPfVal
import Definitions.hex_38.hex_a7.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ConjugateMinimaInstance
import Definitions.hex_97.hex_a3.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GramSpace
import Definitions.hex_75.hex_22.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_QBound
import Definitions.hex_ea.hex_59.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepRun
import Definitions.hex_c0.hex_9b.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegXInst
import Definitions.hex_56.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_Adm3OfExtension
import Definitions.hex_b0.hex_cc.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroSplitOfLocalAndSum
import Definitions.hex_f8.hex_ab.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_SpanResCharNeBot
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_d9.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_SumSingleEmbeddingExtendLe
import Definitions.hex_63.hex_46.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_StarRingExtOfStar
import Definitions.hex_3a.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HalfPrincipalAndSplit
import Definitions.hex_49.hex_99.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsProductDataCopiesTrivialisationValuation
import Definitions.hex_aa.hex_79.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DepthBoundOfTwoSteps
import Definitions.hex_d6.hex_26.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IInfThetaGeneratorsLeLocalDepthPrimeToLevelStatement
import Definitions.hex_02.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ThetaDepthLeScaledRuleValueStatement
import Definitions.hex_4a.hex_df.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsShortBasisUniformizationLatticeStatement
import Definitions.hex_84.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsUniformisedModelIntegralChartAtPointStatement
import Definitions.hex_6d.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UnscaledWeightDepthFiniteBoundedAboveChartsStatement
import Definitions.hex_0a.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ThetaLatticeDepthLeAtPlacesPrimeToLevel
import Theorems.hex_80.hex_51.Thm_GlobalTheory_UnivPol_isUnit_natCast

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
open AlgebraicGeometry CategoryTheory NumberField IsLocalRing IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.MainNotions.Gaps.EtaleWeightGaps
open GlobalTheory.PtTie
open GlobalTheory GlobalTheory.DepthPrimeToLevel

theorem GlobalTheory.DepthPrimeToLevel.isUnit_natCast {K : Type} [Field K] [NumberField K] (la : HeightOneSpectrum (𝓞 K)) (S : CDVR)
    (io : K →+* S.Fr) (e : ℕ) (ho : OverLa la S.V io e) (N : ℕ) (hN : ((N : ℕ) : 𝓞 K) ∉ la.asIdeal) :
    IsUnit ((N : ℕ) : S.V) := by sorry
