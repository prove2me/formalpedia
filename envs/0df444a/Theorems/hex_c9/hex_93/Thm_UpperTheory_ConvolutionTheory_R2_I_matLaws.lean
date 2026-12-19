-- Prove2me | Theorems.hex_c9.hex_93.Thm_UpperTheory_ConvolutionTheory_R2_I_matLaws
-- name    : UpperTheory.ConvolutionTheory.R2.I.matLaws
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-19T00:44:46.419822+00:00
-- url     : https://prove2.me/theorems/c993acf6-341d-589e-b15c-a8a6e1be7303
-- title:
--   I: mat Laws
-- statement:
--   The I construction uses the mat Laws property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/SpecialLinearCosets/MatLaws.lean#L52-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/SpecialLinearCosets/MatLaws.lean#L52-L126

import Definitions.hex_e7.hex_dd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_SpecialLinearCosets_GoodU
import Definitions.hex_85.hex_a3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnramifiedSplitting_SgLaws
import Definitions.hex_88.hex_d8.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_SpecialLinearCosets_MatLaws
import Theorems.hex_3f.hex_bb.Thm_CrisAway_Bridge_CrisLoc_CrisAwayLemmas_away
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_74.hex_d7.Thm_Formalism_HC_D7_q4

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
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.H UpperTheory.ConvolutionTheory.R2.I
open scoped Classical

theorem UpperTheory.ConvolutionTheory.R2.I.matLaws :
    ∀ (F : Type) [Field F] [NumberField F] (v : P F) (δ : F) (θ : Kv v), θ ^ 2 = algebraMap F (Kv v) δ → θ ≠ 0 →
      (∀ m : M2 v, ∃ y : V4 F, ∀ X, mat v θ (X + y) = mat v θ X + m ∧ away v (X + y) = away v X) ∧
      (∀ X Y, B4 δ Y X = B4 δ (away v Y) (away v X) + sg v (BM (mat v θ Y) (mat v θ X))) ∧
      (∀ b X, sg v b * q4 δ X = sg v (-(b * (mat v θ X).det))) ∧
      Continuous (mat v θ) ∧ Continuous (away v) ∧ (∀ X, away v (away v X) = away v X) ∧
      ∀ X, mat v θ (away v X) = 0 := by sorry
