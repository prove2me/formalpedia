-- Prove2me | Theorems.hex_59.hex_78.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_self_adjoint_section_holds
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.self_adjoint_section_holds
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:52:33.43006+00:00
-- url     : https://prove2.me/theorems/5978f55c-000d-5bce-9e53-90bb0777113a
-- title:
--   JA: self adjoint section holds
-- statement:
--   The JA construction uses the self adjoint section holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASASecFinal.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASASecFinal.lean#L8-L10

import Definitions.hex_56.hex_86.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SelfAdjointDescentHolds
import Definitions.hex_d1.hex_87.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASASecRad
import Definitions.hex_1c.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASASecCover
import Definitions.hex_eb.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASASecAsm
import Definitions.hex_74.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASASecFinal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA

theorem Formalism.FourierDecayAlt.P.CutMP.JA.self_adjoint_section_holds : Formalism.FourierDecayAlt.P.CutMP.JA.SA.SASection := by sorry
