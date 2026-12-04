-- Prove2me | Theorems.hex_a1.hex_a7.Thm_Formalism_FourierDecayAlt_P_CutMP_ER_energyReal_of_capAdj
-- name    : Formalism.FourierDecayAlt.P.CutMP.ER.energyReal_of_capAdj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:07:11.106454+00:00
-- url     : https://prove2.me/theorems/a1a7ccad-109e-504d-8b63-ebd9444e71f3
-- title:
--   ER: energy Real of cap Adj
-- statement:
--   The ER construction uses the energy Real of cap Adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutERAsm.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutERAsm.lean#L9-L11

import Definitions.hex_cb.hex_f4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutER
import Definitions.hex_7e.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutERCap
import Definitions.hex_31.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutERCV
import Definitions.hex_4e.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutERComm
import Definitions.hex_1f.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutERCapAdjFrom
import Definitions.hex_d9.hex_44.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutERAsm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.ER

theorem Formalism.FourierDecayAlt.P.CutMP.ER.energyReal_of_capAdj (hA : CapAdj) : Formalism.FourierDecayAlt.P.CutMP.EnergyReal := by sorry
