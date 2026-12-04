-- Prove2me | Theorems.hex_be.hex_98.Thm_P2M_Formalism_L2_KerInert_PN_subst_rescale__3f320010881e
-- name    : P2M_Formalism_L2_KerInert_PN_subst_rescale__3f320010881e
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:45:18.557638+00:00
-- url     : https://prove2.me/theorems/be986db1-daf2-5e27-bcfa-c50e92121f7c
-- title:
--   P2 M Formalism L2 Ker Inert PN subst rescale  3f320010881e: P2 M Formalism L2 Ker Inert PN subst rescale  3f320010881e
-- statement:
--   The P2 M Formalism L2 Ker Inert PN subst rescale  3f320010881e construction uses the P2 M Formalism L2 Ker Inert PN subst rescale  3f320010881e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/PhNorm.lean#L96-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/PhNorm.lean#L96-L104

import Definitions.hex_30.hex_f5.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_EndInt
import Definitions.hex_dc.hex_d0.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsBeW
import Definitions.hex_70.hex_c2.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalC
import Definitions.hex_b4.hex_57.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_HasCMByStable
import Definitions.hex_b3.hex_02.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_SecondCoeffConsistency
import Definitions.hex_dd.hex_44.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OneLetterGaussSharpTranslateHolds
import Definitions.hex_33.hex_ff.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_PhNorm
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst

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

theorem P2M_Formalism_L2_KerInert_PN_subst_rescale__3f320010881e (a : K) (f : PowerSeries K) {g : PowerSeries K} (hg : PowerSeries.constantCoeff g = 0) :
    PowerSeries.subst g (PowerSeries.rescale a f) = PowerSeries.subst (PowerSeries.C a * g) f := by sorry

alias «Formalism».«L2».«KerInert».«PN».«subst_rescale'» := P2M_Formalism_L2_KerInert_PN_subst_rescale__3f320010881e
