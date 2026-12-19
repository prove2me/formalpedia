-- Prove2me | Theorems.hex_ba.hex_ea.Thm_GlobalTheory_CompanionTheory_Ar_Num_LineCk_exists_pow_mul_eq
-- name    : GlobalTheory.CompanionTheory.Ar.Num.LineCk.exists_pow_mul_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T04:20:16.195453+00:00
-- url     : https://prove2.me/theorems/baea55c3-30b4-584f-8231-a810920a8868
-- title:
--   Line Ck: exists pow mul eq
-- statement:
--   The Line Ck construction uses the exists pow mul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/LineBundleModelDegree.lean#L17-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/LineBundleModelDegree.lean#L17-L36

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_0c.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ClassListMapDomainPerm
import Definitions.hex_2f.hex_84.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChernClassOnFlagPairStatement
import Definitions.hex_24.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LineBundleModelDegree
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

theorem GlobalTheory.CompanionTheory.Ar.Num.LineCk.exists_pow_mul_eq {R : Type*} [CommRing R] (w A B : R)
    (h : ∀ p : Ideal R, p.IsPrime → w ∉ p → ∃ U V : R, U ∉ p ∧ U * A = V * B) :
    ∃ (n : ℕ) (r : R), w ^ n * A = r * B := by sorry
