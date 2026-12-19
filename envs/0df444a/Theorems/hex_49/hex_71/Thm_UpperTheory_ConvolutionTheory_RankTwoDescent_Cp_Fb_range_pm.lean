-- Prove2me | Theorems.hex_49.hex_71.Thm_UpperTheory_ConvolutionTheory_RankTwoDescent_Cp_Fb_range_pm
-- name    : UpperTheory.ConvolutionTheory.RankTwoDescent.Cp.Fb.range_pm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T02:05:18.572761+00:00
-- url     : https://prove2.me/theorems/497118e2-06c0-5af4-a3f2-171da8f90b72
-- title:
--   Fb: range pm
-- statement:
--   The Fb construction uses the range pm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SplitEigenfunctions/OrbitMeasurability/MeasurableSetUS.lean#L120-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SplitEigenfunctions/OrbitMeasurability/MeasurableSetUS.lean#L120-L134

import Definitions.hex_ec.hex_fe.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_OrbitMeasurability_PerCont
import Definitions.hex_07.hex_f6.Def_Development_AutomorphicArithmetic_WhittakerHecke_IsCompactIntegralIdeleUnitsAndAbsEqOne
import Definitions.hex_5b.hex_15.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_OrbitMeasurability_MeasurableSetUS
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.Ff
open scoped Classical
open scoped ENNReal NNReal
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.RankTwoDescent UpperTheory.ConvolutionTheory.RankTwoDescent.Cp UpperTheory.ConvolutionTheory.RankTwoDescent.Cp.Fb

theorem UpperTheory.ConvolutionTheory.RankTwoDescent.Cp.Fb.range_pm : Set.range pm = {x : GG | GroundTheory.Automorphic.AdelicGLn.det ℚ 2 (x : GL (Fin 2) (A ℚ)) ∈ UU} := by sorry
