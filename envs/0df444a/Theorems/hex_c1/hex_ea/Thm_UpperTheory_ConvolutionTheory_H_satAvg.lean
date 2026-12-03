-- Prove2me | Theorems.hex_c1.hex_ea.Thm_UpperTheory_ConvolutionTheory_H_satAvg
-- name    : UpperTheory.ConvolutionTheory.H.satAvg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T15:52:42.929276+00:00
-- url     : https://prove2.me/theorems/c1eaa61f-972a-5b59-af90-d6d264e42843
-- title:
--   H: sat Avg
-- statement:
--   The H construction uses the sat Avg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SphericalHeckeOperators/SatAvg.lean#L167-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SphericalHeckeOperators/SatAvg.lean#L167-L227

import Definitions.hex_c5.hex_a1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_SymSum
import Definitions.hex_a0.hex_c4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_Mac
import Definitions.hex_94.hex_13.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_HlEval
import Definitions.hex_22.hex_09.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_ThPMul
import Definitions.hex_cd.hex_12.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_SatAvg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GroundTheory.Automorphic GroundTheory.Automorphic.Spherical GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa UpperTheory.ConvolutionTheory.H

theorem UpperTheory.ConvolutionTheory.H.satAvg :
    ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ)
      [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)] (μ : Measure (GL (Fin n) F)) [μ.IsHaarMeasure], μ (integralGL F n : Set (GL (Fin n) F)) = 1 →
      ∀ r : LaurentRing n, Dom (r * dPol n 1) →
      ∀ h : SphericalHecke μ (F := F) (n := n), satakeTransform μ h = symSum (r * dPol n ((qF F : ℂ))⁻¹) →
        vPoly n ((qF F : ℂ))⁻¹ • groupConv μ (oneK F n) (groupConv μ (thP μ (r * dPol n 1)) (oneK F n)) = fun x => (h : HeckeAlgebra μ) x := by sorry
