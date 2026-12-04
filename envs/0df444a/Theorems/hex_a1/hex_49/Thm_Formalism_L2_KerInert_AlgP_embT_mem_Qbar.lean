-- Prove2me | Theorems.hex_a1.hex_49.Thm_Formalism_L2_KerInert_AlgP_embT_mem_Qbar
-- name    : Formalism.L2.KerInert.AlgP.embT_mem_Qbar
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T13:36:50.4262+00:00
-- url     : https://prove2.me/theorems/a149e176-ca7d-5847-98a6-75dfdf3ed431
-- title:
--   Alg P: emb T mem Qbar
-- statement:
--   The Alg P construction uses the emb T mem Qbar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/AlgTrans.lean#L157-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/AlgTrans.lean#L157-L159

import Definitions.hex_48.hex_73.Def_Formalism_LocalToGlobal_InertKernelTheory_KerTransAll
import Definitions.hex_83.hex_f9.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FourthTensorThetaEqKernel
import Definitions.hex_40.hex_79.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_QuasiPeriodConstUnique
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_73.hex_9c.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_TopsChoicePartA
import Definitions.hex_4b.hex_26.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AlgTrans
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4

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
open Formalism.L2.Th1.H (imgLat pow4 stdLat relIdx altE IsReps dualLat)
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}

theorem Formalism.L2.KerInert.AlgP.embT_mem_Qbar (τ : D.what₂.Tau) (x : D.host.E) : Formalism.MainNotions.TaylorLogMetric.embT D τ x ∈ Formalism.MainNotions.TaylorLogMetric.Qbar := by sorry
