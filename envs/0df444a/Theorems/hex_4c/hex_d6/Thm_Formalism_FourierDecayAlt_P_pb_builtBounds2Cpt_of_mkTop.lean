-- Prove2me | Theorems.hex_4c.hex_d6.Thm_Formalism_FourierDecayAlt_P_pb_builtBounds2Cpt_of_mkTop
-- name    : Formalism.FourierDecayAlt.P.pb_builtBounds2Cpt_of_mkTop
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T07:08:08.346662+00:00
-- url     : https://prove2.me/theorems/4cd64e18-f649-5d91-8fdc-1929b8b3904f
-- title:
--   P: pb built Bounds2 Cpt of mk Top
-- statement:
--   The P construction uses the pb built Bounds2 Cpt of mk Top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PbBuiltBounds2CptOfMkTop.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PbBuiltBounds2CptOfMkTop.lean#L6-L7

import Definitions.hex_dc.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BuiltBoundsCompactOfHeadTop
import Definitions.hex_2d.hex_ef.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbHeadTopOfMkTop
import Definitions.hex_78.hex_96.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbBuiltBounds2CptOfMkTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P

theorem Formalism.FourierDecayAlt.P.pb_builtBounds2Cpt_of_mkTop (hM : CutEX.MkTop) : Formalism.FourierDecayAlt.KB.BuiltBounds2Cpt := by sorry
