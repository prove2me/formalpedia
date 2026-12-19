-- Prove2me | Theorems.hex_b1.hex_a7.Thm_UpperTheory_ConvolutionTheory_T_haar_norm
-- name    : UpperTheory.ConvolutionTheory.T.haar_norm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-19T02:45:05.748692+00:00
-- url     : https://prove2.me/theorems/b1a7008c-8cce-5abd-b9e3-7898bce7d7f9
-- title:
--   T: haar norm
-- statement:
--   The T construction uses the haar norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TraceSplitting/CoreDescOf.lean#L15-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TraceSplitting/CoreDescOf.lean#L15-L22

import Definitions.hex_57.hex_83.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TraceSplitting_SplitStable
import Definitions.hex_e4.hex_f6.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TraceSplitting_CoreDescOf
import Theorems.hex_5e.hex_6f.Thm_Formalism_FourierDecayAlt_P_LEx1_L1
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_ff.hex_81.Thm_Formalism_FourierDecayAlt_P_LEx2_L1
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain Filter
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.CuspidalSpectrum GroundTheory.Global GroundTheory.Global.SemiLocal
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.L1 Formalism.BasicNotions GlobalTheory.PRep GlobalTheory.CuspRep GlobalTheory.SmGL GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets
open Formalism.L2.Host UpperTheory.V.Published UpperTheory.CBC
open scoped Classical
open scoped ComplexConjugate
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.T

theorem UpperTheory.ConvolutionTheory.T.haar_norm (K : Type) [Field K] [NumberField K] (n : ℕ) (x : Pl K) [MeasurableSpace (Gw n x)] [BorelSpace (Gw n x)] :
    ∃ mm : Measure (Gw n x), mm.IsHaarMeasure ∧ mm (GLnLocal.integralGL (x.adicCompletion K) n) = 1 := by sorry
