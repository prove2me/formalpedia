-- Prove2me | Theorems.hex_56.hex_4c.Thm_Formalism_FourierDecayAlt_P_CutMP_inverse_alpha_left_minus
-- name    : Formalism.FourierDecayAlt.P.CutMP.inverse_alpha_left_minus
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:14:00.008607+00:00
-- url     : https://prove2.me/theorems/564c529f-ae8a-5b9d-94a2-6d1b6fc41140
-- title:
--   Cut MP: inverse alpha left minus
-- statement:
--   The Cut MP construction uses the inverse alpha left minus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvCB.lean#L497-L518
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvCB.lean#L497-L518

import Definitions.hex_8b.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvDefs
import Definitions.hex_89.hex_c4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdjointInverseTranslate_DetTransposeApply
import Definitions.hex_eb.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvCB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
open Matrix
noncomputable section
open RInvCB

theorem Formalism.FourierDecayAlt.P.CutMP.inverse_alpha_left_minus : RInvAlphaLeftM := by sorry
