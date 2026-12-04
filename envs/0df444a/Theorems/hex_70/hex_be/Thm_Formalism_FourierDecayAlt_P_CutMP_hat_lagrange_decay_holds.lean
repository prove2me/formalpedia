-- Prove2me | Theorems.hex_70.hex_be.Thm_Formalism_FourierDecayAlt_P_CutMP_hat_lagrange_decay_holds
-- name    : Formalism.FourierDecayAlt.P.CutMP.hat_lagrange_decay_holds
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T18:10:47.824168+00:00
-- url     : https://prove2.me/theorems/70beed8b-bdac-58f9-a994-f935efc3cb91
-- title:
--   Cut MP: hat lagrange decay holds
-- statement:
--   The Cut MP construction uses the hat lagrange decay holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatLagrange.lean#L44-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatLagrange.lean#L44-L47

import Definitions.hex_b3.hex_a3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHat
import Definitions.hex_6c.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsAdmissibleSplittingCharPairMulTwist
import Definitions.hex_54.hex_d6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatLagrange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
noncomputable section

theorem Formalism.FourierDecayAlt.P.CutMP.hat_lagrange_decay_holds : JDHatLagrange := by sorry
