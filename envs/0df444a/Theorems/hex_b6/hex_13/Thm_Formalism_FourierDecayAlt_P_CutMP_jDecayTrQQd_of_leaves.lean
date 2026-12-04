-- Prove2me | Theorems.hex_b6.hex_13.Thm_Formalism_FourierDecayAlt_P_CutMP_jDecayTrQQd_of_leaves
-- name    : Formalism.FourierDecayAlt.P.CutMP.jDecayTrQQd_of_leaves
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:41:21.87563+00:00
-- url     : https://prove2.me/theorems/b613afdd-b628-55d7-b191-45ea57f34f34
-- title:
--   Cut MP: j Decay Tr QQd of leaves
-- statement:
--   The Cut MP construction uses the j Decay Tr QQd of leaves property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDQQ.lean#L58-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDQQ.lean#L58-L141

import Definitions.hex_6c.hex_a4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDRed
import Definitions.hex_b3.hex_a3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHat
import Definitions.hex_70.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDJDJComm
import Definitions.hex_59.hex_99.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDQQ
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
open NumberField
noncomputable section

theorem Formalism.FourierDecayAlt.P.CutMP.jDecayTrQQd_of_leaves (h1 : JDHatBdd) (h2 : JDHatOpQQ) (h3 : JDJComm) (h4 : JDCCLower) (h5 : TransferSquareIntegrable)
    (h6 : BoundedOperatorsSquareIntegrable) : JDecayTrQQd := by sorry
