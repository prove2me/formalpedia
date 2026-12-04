-- Prove2me | Theorems.hex_d0.hex_a6.Thm_P2M_Formalism_L2_KerInert_PN_g_change__647c3f92021b
-- name    : P2M_Formalism_L2_KerInert_PN_g_change__647c3f92021b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T15:44:53.823836+00:00
-- url     : https://prove2.me/theorems/d0a61430-6d83-5435-947f-3753683eb89b
-- title:
--   P2 M Formalism L2 Ker Inert PN g change  647c3f92021b: P2 M Formalism L2 Ker Inert PN g change  647c3f92021b
-- statement:
--   The P2 M Formalism L2 Ker Inert PN g change  647c3f92021b construction uses the P2 M Formalism L2 Ker Inert PN g change  647c3f92021b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/PhNorm.lean#L20-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/PhNorm.lean#L20-L26

import Definitions.hex_30.hex_f5.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_EndInt
import Definitions.hex_dc.hex_d0.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsBeW
import Definitions.hex_70.hex_c2.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalC
import Definitions.hex_b4.hex_57.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_HasCMByStable
import Definitions.hex_b3.hex_02.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_SecondCoeffConsistency
import Definitions.hex_dd.hex_44.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OneLetterGaussSharpTranslateHolds
import Definitions.hex_33.hex_ff.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_PhNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.PN
open Formalism.L2.KerInert.VC
variable {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K) (C : WeierstrassCurve.VariableChange K)

theorem P2M_Formalism_L2_KerInert_PN_g_change__647c3f92021b : Formalism.L2.Th1.A.g₂ (C • W) = ((C.u⁻¹ : Kˣ) : K) ^ 4 * Formalism.L2.Th1.A.g₂ W ∧
    Formalism.L2.Th1.A.g₃ (C • W) = ((C.u⁻¹ : Kˣ) : K) ^ 6 * Formalism.L2.Th1.A.g₃ W := by sorry

alias «Formalism».«L2».«KerInert».«PN».«g_change'» := P2M_Formalism_L2_KerInert_PN_g_change__647c3f92021b
