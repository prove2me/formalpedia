-- Prove2me | Theorems.hex_c7.hex_32.Thm_UpperTheory_ConvolutionTheory_G3_intUniq
-- name    : UpperTheory.ConvolutionTheory.G3.intUniq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:16:03.429997+00:00
-- url     : https://prove2.me/theorems/c732a6d5-1566-5f10-9090-1f5e044adc3e
-- title:
--   G3: int Uniq
-- statement:
--   The G3 construction uses the int Uniq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/OrbitNormCounting/IntUniq.lean#L36-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/OrbitNormCounting/IntUniq.lean#L36-L60

import Definitions.hex_d0.hex_cd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_OrbitNormCounting_NormCount
import Definitions.hex_f6.hex_6d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_OrbitNormCounting_Transl
import Definitions.hex_d1.hex_16.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_ConjSep
import Definitions.hex_a5.hex_4d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_ExistsNotMem
import Definitions.hex_c3.hex_48.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_GalBase
import Definitions.hex_91.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmField
import Definitions.hex_5b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalTwistContinuousInvolutionIntegralProperties
import Definitions.hex_62.hex_56.Def_Development_AutomorphicArithmetic_UnitaryInvolutions_EventuallyMapMemMaximalCompactGL
import Definitions.hex_5e.hex_62.Def_Development_AutomorphicArithmetic_UnitaryInvolutions_EventuallySeparableOfIntegralModel
import Definitions.hex_1d.hex_a4.Def_Development_AutomorphicArithmetic_UnitaryInvolutions_UnitaryInvolutionStabilizesIntegralAtNonsplit
import Definitions.hex_a6.hex_cb.Def_Development_AutomorphicArithmetic_Foundations_Convolution_OrbitNormCounting_IntUniq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT
open scoped Classical TensorProduct

theorem UpperTheory.ConvolutionTheory.G3.intUniq :
    UpperTheory.ConvolutionTheory.G3.IntUniq := by sorry
