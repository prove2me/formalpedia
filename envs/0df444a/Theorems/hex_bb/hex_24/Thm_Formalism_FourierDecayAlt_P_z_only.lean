-- Prove2me | Theorems.hex_bb.hex_24.Thm_Formalism_FourierDecayAlt_P_z_only
-- name    : Formalism.FourierDecayAlt.P.z_only
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T03:23:56.851812+00:00
-- url     : https://prove2.me/theorems/bb24af93-2ea2-569d-bd1a-89ee140dc249
-- title:
--   P: z only
-- statement:
--   The P construction uses the z only property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ZOnly.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ZOnly.lean#L6-L7

import Definitions.hex_7d.hex_c3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZOnlyOfLeviCurve
import Definitions.hex_17.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianPartLevi
import Definitions.hex_15.hex_87.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZOnly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P

theorem Formalism.FourierDecayAlt.P.z_only : LevelPointCoordinates.ZOnly := by sorry
