-- Prove2me | Theorems.hex_ce.hex_72.Thm_Formalism_FourierDecayAlt_P_CutBP_germ_data_top_level
-- name    : Formalism.FourierDecayAlt.P.CutBP.germ_data_top_level
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T15:04:44.29872+00:00
-- url     : https://prove2.me/theorems/ce721137-c156-5e3a-b4dd-1d5ae14ac62d
-- title:
--   Cut BP: germ data top level
-- statement:
--   The Cut BP construction uses the germ data top level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGermTopAll.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGermTopAll.lean#L9-L11

import Definitions.hex_fe.hex_cb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermTopA
import Definitions.hex_0c.hex_f6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermTopB
import Definitions.hex_d6.hex_e8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermTopC
import Definitions.hex_61.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermTopD
import Definitions.hex_6e.hex_80.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermTopFields
import Definitions.hex_1f.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermTopAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP

theorem Formalism.FourierDecayAlt.P.CutBP.germ_data_top_level : GermDataTopAll := by sorry
