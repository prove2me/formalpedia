-- Prove2me | Theorems.hex_d6.hex_0b.Thm_PositivityTheory_HtPt_Pflag_aeval_neg_hsymm
-- name    : PositivityTheory.HtPt.Pflag.aeval_neg_hsymm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:27:46.638839+00:00
-- url     : https://prove2.me/theorems/d60b319c-cca2-5b05-b3cd-fc7d298a61e7
-- title:
--   Pflag: aeval neg hsymm
-- statement:
--   The Pflag construction uses the aeval neg hsymm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/PflagInd.lean#L21-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/PflagInd.lean#L21-L31

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_64.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_PluckerCoord
import Definitions.hex_98.hex_8d.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_TrivFlagKills
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_b0.hex_32.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PHsymmShift
import Definitions.hex_bb.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwistedDualGensExist
import Definitions.hex_5b.hex_b9.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSymmetricSpanHsymm
import Definitions.hex_b4.hex_51.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_NumericalSegreClosed
import Definitions.hex_8b.hex_7b.Def_Development_WeilBound_CoreStatements_IdealCycleValues_ProjIdealIndependentOfBasis
import Definitions.hex_d4.hex_3b.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_PflagZ
import Definitions.hex_b4.hex_2b.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_PflagInd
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
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Pflag

theorem PositivityTheory.HtPt.Pflag.aeval_neg_hsymm (N a : ℕ) :
    aeval (fun i => (-X i : MvPolynomial (Fin N) ℝ)) (hsymm (Fin N) ℝ a) =
      C ((-1 : ℝ) ^ a) * hsymm (Fin N) ℝ a := by sorry
