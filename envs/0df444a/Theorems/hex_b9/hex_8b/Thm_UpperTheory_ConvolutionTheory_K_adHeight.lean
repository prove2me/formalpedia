-- Prove2me | Theorems.hex_b9.hex_8b.Thm_UpperTheory_ConvolutionTheory_K_adHeight
-- name    : UpperTheory.ConvolutionTheory.K.adHeight
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:31:51.944763+00:00
-- url     : https://prove2.me/theorems/b98b92e5-8752-57d6-8927-968c31a3bbff
-- title:
--   K: ad Height
-- statement:
--   The K construction uses the ad Height property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/AdHeight.lean#L77-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/AdHeight.lean#L77-L91

import Definitions.hex_ee.hex_a2.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Height
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_a1.hex_88.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTransport
import Definitions.hex_02.hex_19.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_AdHeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GroundTheory.Automorphic GroundTheory.Automorphic.Reduction Formalism.L2.Host

theorem UpperTheory.ConvolutionTheory.K.adHeight :
    ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (σ : K ≃+* K) (g : AdelicGLn.AdelicGL K n),
      AutomorphicForm.height (Matrix.GeneralLinearGroup.map (CT.adMap σ) g : AdelicGLn.AdelicGL K n) = AutomorphicForm.height g := by sorry
