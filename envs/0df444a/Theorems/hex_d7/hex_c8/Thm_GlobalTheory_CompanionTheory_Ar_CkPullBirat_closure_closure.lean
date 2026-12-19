-- Prove2me | Theorems.hex_d7.hex_c8.Thm_GlobalTheory_CompanionTheory_Ar_CkPullBirat_closure_closure
-- name    : GlobalTheory.CompanionTheory.Ar.CkPullBirat.closure_closure
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T04:07:40.121484+00:00
-- url     : https://prove2.me/theorems/d7c8a5a6-3b04-5da9-8d82-54398420ee97
-- title:
--   Ck Pull Birat: closure closure
-- statement:
--   The Ck Pull Birat construction uses the closure closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/SameGenericBaseExtension.lean#L118-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/SameGenericBaseExtension.lean#L118-L130

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_64.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_PluckerCoord
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_0c.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ClassListMapDomainPerm
import Definitions.hex_f5.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairNumberRelabel
import Definitions.hex_3f.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinJoinPull
import Definitions.hex_c3.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SameGenericFlagComparisonStatement
import Definitions.hex_09.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SameGenericBundleChain
import Definitions.hex_5e.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SameGenericFlagDifferenceStatement
import Definitions.hex_8b.hex_f2.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XPullPreserve
import Definitions.hex_f8.hex_5c.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XRelabelBundle
import Definitions.hex_00.hex_15.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SameGenericBaseExtension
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.CkPullBirat
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (restrictChart)

theorem GlobalTheory.CompanionTheory.Ar.CkPullBirat.closure_closure {O : Type} [CommRing O] {Ω : Type} [Field Ω] [Algebra O Ω] {V : Type}
    [AddCommGroup V] [Module Ω V] (R R' : Subalgebra O Ω) (h : R ≤ R') (L : AddSubgroup V) :
    AddSubgroup.closure {v | ∃ a ∈ R', ∃ e ∈ AddSubgroup.closure {v | ∃ a ∈ R, ∃ e ∈ L, v = a • e},
      v = a • e} = AddSubgroup.closure {v | ∃ a ∈ R', ∃ e ∈ L, v = a • e} := by sorry
