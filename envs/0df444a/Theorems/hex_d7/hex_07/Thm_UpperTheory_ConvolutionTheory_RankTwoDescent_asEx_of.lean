-- Prove2me | Theorems.hex_d7.hex_07.Thm_UpperTheory_ConvolutionTheory_RankTwoDescent_asEx_of
-- name    : UpperTheory.ConvolutionTheory.RankTwoDescent.asEx_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T00:59:10.282857+00:00
-- url     : https://prove2.me/theorems/d707091b-c9a6-558b-aa8c-e1c8d498915e
-- title:
--   Rank Two Descent: as Ex of
-- statement:
--   The Rank Two Descent construction uses the as Ex of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SplitEigenfunctions/InfinitePlaceGluing/PairCases.lean#L261-L340
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SplitEigenfunctions/InfinitePlaceGluing/PairCases.lean#L261-L340

import Definitions.hex_d6.hex_d3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_Entire
import Definitions.hex_e4.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvOneSubBound
import Definitions.hex_c4.hex_79.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHecke
import Definitions.hex_a3.hex_e0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PairCases
import Definitions.hex_33.hex_82.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_InfinitePlaceGluing_PairCases
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep UpperTheory.ConvolutionTheory.R2
open UpperTheory.ConvolutionTheory.RankTwoDescent GroundTheory.Global
open UpperTheory.ConvolutionTheory.RankTwoDescent.MultiplicativeMajorants

theorem UpperTheory.ConvolutionTheory.RankTwoDescent.asEx_of :
    SatU → AsEx := by sorry
