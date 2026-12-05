-- Prove2me | Theorems.hex_87.hex_17.Thm_Formalism_L2_KerInert_AlgP_prodFn_analytic
-- name    : Formalism.L2.KerInert.AlgP.prodFn_analytic
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T13:47:52.476762+00:00
-- url     : https://prove2.me/theorems/8717032d-e6c0-429d-9588-510528a15d00
-- title:
--   Alg P: prod Fn analytic
-- statement:
--   The Alg P construction uses the prod Fn analytic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/AlgTrans.lean#L63-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/AlgTrans.lean#L63-L69

import Definitions.hex_48.hex_73.Def_Formalism_LocalToGlobal_InertKernelTheory_KerTransAll
import Definitions.hex_83.hex_f9.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FourthTensorThetaEqKernel
import Definitions.hex_40.hex_79.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_QuasiPeriodConstUnique
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_73.hex_9c.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_TopsChoicePartA
import Definitions.hex_4b.hex_26.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AlgTrans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Classical
open Formalism.L2.Th1.H (taylorMv tens4 kernel4 alphaQ stdH matH)
open Formalism.L2.KerInert.AlgP
variable {W : Type} [Fintype W] [DecidableEq W]

theorem Formalism.L2.KerInert.AlgP.prodFn_analytic (f : W → ℂ → ℂ) (hf : ∀ w, Differentiable ℂ (f w)) :
    AnalyticOnNhd ℂ (Formalism.L2.Th1.H.prodFn f) Set.univ := by sorry
