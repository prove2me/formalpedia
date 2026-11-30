-- Prove2me | Theorems.hex_99.hex_10.Thm_Formalism_FourierDecayAlt_P_Qx6_sign_pair_of_lt
-- name    : Formalism.FourierDecayAlt.P.Qx6.sign_pair_of_lt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:58:18.608157+00:00
-- url     : https://prove2.me/theorems/991013e6-fe0a-5055-a0f6-e4481734d6f0
-- title:
--   Qx6: sign pair of lt
-- statement:
--   The Qx6 construction uses the sign pair of lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/QxChain.lean#L1904-L1908
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/QxChain.lean#L1904-L1908

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open Formalism.FourierDecayAlt.Q

theorem Formalism.FourierDecayAlt.P.Qx6.sign_pair_of_lt {m : ℕ} {i i' : Fin m} (h : i < i') :
    sg2 i i' = (-1) ^ (i.val + i'.val + 1) ∧ sg2 i' i = (-1) ^ (i.val + i'.val) := by sorry
