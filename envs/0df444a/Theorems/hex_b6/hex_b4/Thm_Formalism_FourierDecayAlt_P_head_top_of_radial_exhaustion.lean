-- Prove2me | Theorems.hex_b6.hex_b4.Thm_Formalism_FourierDecayAlt_P_head_top_of_radial_exhaustion
-- name    : Formalism.FourierDecayAlt.P.head_top_of_radial_exhaustion
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:53:18.388143+00:00
-- url     : https://prove2.me/theorems/b6b4d526-cb12-59c8-9d04-12a283703651
-- title:
--   P: head top of radial exhaustion
-- statement:
--   The P construction uses the head top of radial exhaustion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HeadTopOfRadialExhaustion.lean#L61-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HeadTopOfRadialExhaustion.lean#L61-L62

import Definitions.hex_28.hex_76.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadTopOfParts
import Definitions.hex_76.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopFirstOfParts
import Definitions.hex_14.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ThetaCompactSupport
import Definitions.hex_ba.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBTAsm
import Definitions.hex_d1.hex_c8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadTopOfRadialExhaustion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P

theorem Formalism.FourierDecayAlt.P.head_top_of_radial_exhaustion (hU5 : PBI.HighestUnipotentIntegral) (hPic : PBI.ExhPic) (hW : PBI.HeadWeightAt) : KB.HeadTop := by sorry
