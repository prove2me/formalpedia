-- Prove2me | Theorems.hex_6a.hex_c2.Thm_UpperTheory_ConvolutionTheory_RankTwoDescent_pairEx
-- name    : UpperTheory.ConvolutionTheory.RankTwoDescent.pairEx
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T03:01:14.675558+00:00
-- url     : https://prove2.me/theorems/6ac24311-9e08-5595-8e2a-7b403ceae849
-- title:
--   Rank Two Descent: pair Ex
-- statement:
--   The Rank Two Descent construction uses the pair Ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SplitEigenfunctions/PairEx.lean#L40-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SplitEigenfunctions/PairEx.lean#L40-L72

import Definitions.hex_a7.hex_df.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_ProdBd
import Definitions.hex_bb.hex_6b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_IILaws
import Definitions.hex_2a.hex_84.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_DerCurve
import Definitions.hex_46.hex_7b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CoefZero
import Definitions.hex_a0.hex_bd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_MeanZero
import Definitions.hex_78.hex_3a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_UnitsCpt
import Definitions.hex_76.hex_16.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_WeilRepresentation_Stable
import Definitions.hex_e7.hex_ee.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnramifiedSplitting_SpanCont
import Definitions.hex_88.hex_60.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_PairEx
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.H UpperTheory.V.Z.Bc
open UpperTheory.V.Af.Smo (Eig EigAt)
open UpperTheory.ConvolutionTheory.RankTwoDescent

theorem UpperTheory.ConvolutionTheory.RankTwoDescent.pairEx :
    PairEx := by sorry
