-- Prove2me | Theorems.hex_d7.hex_70.Thm_Formalism_L2_Th1_E_Shift_in_kernel_of_one_lt_norm_x
-- name    : Formalism.L2.Th1.E.Shift.in_kernel_of_one_lt_norm_x
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T18:43:05.995607+00:00
-- url     : https://prove2.me/theorems/d7709e96-8722-50d1-979c-a45ff97d193d
-- title:
--   Shift: in kernel of one lt norm x
-- statement:
--   The Shift construction uses the in kernel of one lt norm x property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/TorsionTranslationPowers/NonsingularJetNorms/OneLtNormXOfInKernel.lean#L70-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/TorsionTranslationPowers/NonsingularJetNorms/OneLtNormXOfInKernel.lean#L70-L73

import Definitions.hex_d0.hex_ec.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementS
import Definitions.hex_8e.hex_42.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_FacShapeZero
import Definitions.hex_9a.hex_d1.Def_Formalism_EllipticTorsion_FormalGroupPointsNoTorsion
import Definitions.hex_97.hex_24.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_Taylor0ConstMul
import Definitions.hex_c2.hex_78.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_OneLtNormXOfInKernel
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
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.E
open Formalism.L2.Th1.E.Shift
variable {K : Type} [NormedField K] (W : WeierstrassCurve K)

theorem Formalism.L2.Th1.E.Shift.in_kernel_of_one_lt_norm_x (R : W.toAffine.Point) (h : 1 < ‖px W R‖) : Formalism.ELL.InFormalGroupPoints R := by sorry
