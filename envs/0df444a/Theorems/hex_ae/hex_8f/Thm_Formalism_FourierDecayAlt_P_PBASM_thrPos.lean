-- Prove2me | Theorems.hex_ae.hex_8f.Thm_Formalism_FourierDecayAlt_P_PBASM_thrPos
-- name    : Formalism.FourierDecayAlt.P.PBASM.thrPos
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:55:33.608269+00:00
-- url     : https://prove2.me/theorems/ae8f38b3-d40f-5945-a45f-00f3431147f5
-- title:
--   PBASM: thr Pos
-- statement:
--   The PBASM construction uses the thr Pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ThresholdsPositive.lean#L74-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ThresholdsPositive.lean#L74-L78

import Definitions.hex_e1.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BuiltBoundsCompactOfParts
import Definitions.hex_75.hex_6a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ThresholdsPositive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBASM
open Formalism.FourierDecayAlt NumberField
noncomputable section

theorem Formalism.FourierDecayAlt.P.PBASM.thrPos : ThresholdsPositive := by sorry
