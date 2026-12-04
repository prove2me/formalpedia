-- Prove2me | Theorems.hex_c2.hex_af.Thm_Formalism_FourierDecayAlt_P_CutMP_hat_bounded_decay_holds
-- name    : Formalism.FourierDecayAlt.P.CutMP.hat_bounded_decay_holds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T17:47:40.561247+00:00
-- url     : https://prove2.me/theorems/c2af76bf-aa8c-5190-8f40-2932bec7a169
-- title:
--   Cut MP: hat bounded decay holds
-- statement:
--   The Cut MP construction uses the hat bounded decay holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatBdd.lean#L10-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatBdd.lean#L10-L42

import Definitions.hex_9a.hex_a1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJD
import Definitions.hex_6c.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsAdmissibleSplittingCharPairMulTwist
import Definitions.hex_d9.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatBdd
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

theorem Formalism.FourierDecayAlt.P.CutMP.hat_bounded_decay_holds : JDHatBdd := by sorry
