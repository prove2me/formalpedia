-- Prove2me | Theorems.hex_a6.hex_de.Thm_P2M_Formalism_L2_KerInert_PN_subst_smul__9a42437e65ee
-- name    : P2M_Formalism_L2_KerInert_PN_subst_smul__9a42437e65ee
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T15:44:22.594686+00:00
-- url     : https://prove2.me/theorems/a6de7a4b-e9e4-53bc-8ecb-93c681124a6c
-- title:
--   P2 M Formalism L2 Ker Inert PN subst smul  9a42437e65ee: P2 M Formalism L2 Ker Inert PN subst smul  9a42437e65ee
-- statement:
--   The P2 M Formalism L2 Ker Inert PN subst smul  9a42437e65ee construction uses the P2 M Formalism L2 Ker Inert PN subst smul  9a42437e65ee property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/PhNorm.lean#L114-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/PhNorm.lean#L114-L116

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

theorem P2M_Formalism_L2_KerInert_PN_subst_smul__9a42437e65ee {f a : K⟦X⟧} (ha : constantCoeff a = 0) (c : K) : (c • f).subst a = c • (f.subst a) := by sorry

alias «Formalism».«L2».«KerInert».«PN».«subst_smul'» := P2M_Formalism_L2_KerInert_PN_subst_smul__9a42437e65ee
