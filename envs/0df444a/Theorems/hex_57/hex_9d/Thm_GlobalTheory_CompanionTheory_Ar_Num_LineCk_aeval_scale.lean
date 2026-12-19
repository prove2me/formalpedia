-- Prove2me | Theorems.hex_57.hex_9d.Thm_GlobalTheory_CompanionTheory_Ar_Num_LineCk_aeval_scale
-- name    : GlobalTheory.CompanionTheory.Ar.Num.LineCk.aeval_scale
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T04:19:19.344486+00:00
-- url     : https://prove2.me/theorems/579d7fb5-e3ae-5d81-9a3e-eb4b2cfaa091
-- title:
--   Line Ck: aeval scale
-- statement:
--   The Line Ck construction uses the aeval scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/LineBundleModelDegree.lean#L50-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/LineBundleModelDegree.lean#L50-L60

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_0c.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ClassListMapDomainPerm
import Definitions.hex_2f.hex_84.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChernClassOnFlagPairStatement
import Definitions.hex_24.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LineBundleModelDegree
import Theorems.hex_f1.hex_37.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BirationalModelExists_aeval_scale_39b841fa8e25
import Theorems.hex_ce.hex_50.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionLatticeFinite_aeval_scale_b402d5d6bad5
import Theorems.hex_29.hex_90.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalFormDivisor_aeval_scale_d6b95e793f4c
import Theorems.hex_ce.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Inter_SemilocRankFrac_aeval_scale_73809ecd743e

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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.LineCk
variable {O : Type*} [CommRing O] {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem GlobalTheory.CompanionTheory.Ar.Num.LineCk.aeval_scale {A : Type*} [CommRing A] [Algebra O A] (y : (Σ k, ι k) → A) (t : K → A)
    {f : MRing ι O} {b : K → ℕ} (hf : IsMultiHomog f b) :
    aeval (fun p : Σ k, ι k => y p * t p.1) f = aeval y f * ∏ k, t k ^ b k := by sorry
