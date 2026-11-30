-- Prove2me | Theorems.hex_7c.hex_89.Thm_Formalism_FourierDecayAlt_P_CutMP_inverse_alpha_minus_holds
-- name    : Formalism.FourierDecayAlt.P.CutMP.inverse_alpha_minus_holds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:05:46.573184+00:00
-- url     : https://prove2.me/theorems/7c893616-2acb-5044-b2d9-ecd14e374e96
-- title:
--   Cut MP: inverse alpha minus holds
-- statement:
--   The Cut MP construction uses the inverse alpha minus holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvCB.lean#L313-L331
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvCB.lean#L313-L331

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

theorem Formalism.FourierDecayAlt.P.CutMP.inverse_alpha_minus_holds : RInvAlphaM := by sorry
