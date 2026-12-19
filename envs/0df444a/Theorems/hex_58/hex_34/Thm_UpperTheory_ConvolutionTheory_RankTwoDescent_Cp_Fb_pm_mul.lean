-- Prove2me | Theorems.hex_58.hex_34.Thm_UpperTheory_ConvolutionTheory_RankTwoDescent_Cp_Fb_pm_mul
-- name    : UpperTheory.ConvolutionTheory.RankTwoDescent.Cp.Fb.pm_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T02:04:33.686934+00:00
-- url     : https://prove2.me/theorems/5834ea09-3657-537a-89f7-9e5b8dbbd4d4
-- title:
--   Fb: pm mul
-- statement:
--   The Fb construction uses the pm mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SplitEigenfunctions/OrbitMeasurability/MeasurableSetUS.lean#L107-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SplitEigenfunctions/OrbitMeasurability/MeasurableSetUS.lean#L107-L113

import Definitions.hex_ec.hex_fe.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_OrbitMeasurability_PerCont
import Definitions.hex_07.hex_f6.Def_Development_AutomorphicArithmetic_WhittakerHecke_IsCompactIntegralIdeleUnitsAndAbsEqOne
import Definitions.hex_5b.hex_15.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_OrbitMeasurability_MeasurableSetUS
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

theorem UpperTheory.ConvolutionTheory.RankTwoDescent.Cp.Fb.pm_mul (p q : G1 ℚ × US) : pm p * pm q = pm (p.1 * cD (p.2 : (A ℚ)ˣ) q.1, p.2 * q.2) := by sorry
