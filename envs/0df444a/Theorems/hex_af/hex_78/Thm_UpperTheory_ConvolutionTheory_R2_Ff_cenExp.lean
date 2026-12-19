-- Prove2me | Theorems.hex_af.hex_78.Thm_UpperTheory_ConvolutionTheory_R2_Ff_cenExp
-- name    : UpperTheory.ConvolutionTheory.R2.Ff.cenExp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-19T01:24:30.290495+00:00
-- url     : https://prove2.me/theorems/af78ee09-a0ed-568c-9fde-d7de2a302562
-- title:
--   Ff: cen Exp
-- statement:
--   The Ff construction uses the cen Exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/ThetaBounds/CenExp.lean#L87-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/ThetaBounds/CenExp.lean#L87-L108

import Definitions.hex_62.hex_ae.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ThetaBounds_NormInf
import Definitions.hex_eb.hex_11.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ThetaBounds_CenExp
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
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.Ff
open scoped Classical

theorem UpperTheory.ConvolutionTheory.R2.Ff.cenExp :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsTotallyReal F] [IsTotallyComplex E] (_D : Dat F E), CenExp F E := by sorry
