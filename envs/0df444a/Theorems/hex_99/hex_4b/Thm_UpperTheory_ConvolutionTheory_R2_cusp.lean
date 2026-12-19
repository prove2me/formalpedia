-- Prove2me | Theorems.hex_99.hex_4b.Thm_UpperTheory_ConvolutionTheory_R2_cusp
-- name    : UpperTheory.ConvolutionTheory.R2.cusp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T02:53:10.352369+00:00
-- url     : https://prove2.me/theorems/994bc9ce-5555-53c7-adbc-6a30a004b0cb
-- title:
--   R2: cusp
-- statement:
--   The R2 construction uses the cusp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/WeilRepresentation/ImportsBis.lean#L11-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/WeilRepresentation/ImportsBis.lean#L11-L26

import Definitions.hex_48.hex_3e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_Smooth
import Definitions.hex_4e.hex_67.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianProducts_GoodLift
import Definitions.hex_74.hex_04.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianProducts_GoodSpan
import Definitions.hex_6f.hex_a3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianProducts_CuspE
import Definitions.hex_fc.hex_63.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_WeilRepresentation_ImportsBis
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
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.G
open scoped Classical

theorem UpperTheory.ConvolutionTheory.R2.cusp :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsTotallyReal F] [IsTotallyComplex E] (D : Dat F E) (W : Weil D) (M : Meas F) (π : TR.CuspSub F 2), St.Cusp W M π := by sorry
