-- Prove2me | Theorems.hex_6c.hex_8d.Thm_UpperTheory_ConvolutionTheory_R2_I_place
-- name    : UpperTheory.ConvolutionTheory.R2.I.place
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T00:49:16.995473+00:00
-- url     : https://prove2.me/theorems/6c8d6b23-a89d-51a7-b10c-a4b8f9a60520
-- title:
--   I: place
-- statement:
--   The I construction uses the place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/SpecialLinearCosets/EqOfBelowSelf.lean#L86-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/SpecialLinearCosets/EqOfBelowSelf.lean#L86-L131

import Definitions.hex_e7.hex_dd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_SpecialLinearCosets_GoodU
import Definitions.hex_e8.hex_de.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_SpecialLinearCosets_TendstoPowZeroOfValuation
import Definitions.hex_85.hex_a3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnramifiedSplitting_SgLaws
import Definitions.hex_eb.hex_85.Def_GroundTheory_GlobalFields_SemilocalAlgebras_LocalDegree
import Definitions.hex_2b.hex_73.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_SpecialLinearCosets_EqOfBelowSelf
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open UpperTheory.ConvolutionTheory.R2.I.PlaceCoordinates GroundTheory.Global.SemiLocal GroundTheory.Global.AdeleBaseChange

theorem UpperTheory.ConvolutionTheory.R2.I.place :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (D : Dat F E) (v : P F) (w : P E) (i : Kv v ≃+* Kv w), Continuous i →
      (∀ x : F, i (algebraMap F _ x) = algebraMap E _ (algebraMap F E x)) →
      ∃ θ : Kv v, θ ^ 2 = algebraMap F (Kv v) D.δ ∧ θ ≠ 0 ∧ ∀ k, sg w (i k) = sE D v θ k := by sorry
