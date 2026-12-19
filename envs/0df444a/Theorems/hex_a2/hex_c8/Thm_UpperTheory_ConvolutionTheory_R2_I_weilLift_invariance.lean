-- Prove2me | Theorems.hex_a2.hex_c8.Thm_UpperTheory_ConvolutionTheory_R2_I_weilLift_invariance
-- name    : UpperTheory.ConvolutionTheory.R2.I.weilLift_invariance
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T02:24:39.413985+00:00
-- url     : https://prove2.me/theorems/a2c82389-1eca-5598-b6c3-f43cc675b5d0
-- title:
--   I: weil Lift invariance
-- statement:
--   The I construction uses the weil Lift invariance property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/SpecialLinearCosets/NonzeroPlacesInvariant.lean#L37-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/SpecialLinearCosets/NonzeroPlacesInvariant.lean#L37-L46

import Definitions.hex_e7.hex_dd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_SpecialLinearCosets_GoodU
import Definitions.hex_aa.hex_8d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_WeilRepresentation_ImportsMore
import Definitions.hex_08.hex_4a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_WeilRepresentation_One
import Definitions.hex_6e.hex_91.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_SpecialLinearCosets_NonzeroPlacesInvariant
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
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.H UpperTheory.ConvolutionTheory.R2.I
open scoped Classical

theorem UpperTheory.ConvolutionTheory.R2.I.weilLift_invariance :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsTotallyReal F] [IsTotallyComplex E] (D : Dat F E) (W : Weil D) (M : Meas F) (π : TR.CuspSub F 2), ∀ f ∈ π.V, ∀ φ ∈ Fock D.δ, ∀ h (g₀ : G1 F),
      W1 W M (fun g => f.1 (g * gl g₀)) (W.Om g₀ φ) h = W1 W M f.1 φ h := by sorry
