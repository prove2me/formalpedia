-- Prove2me | Theorems.hex_4d.hex_cc.Thm_Formalism_FourierDecayAlt_P_ptie_levTransportHer_of
-- name    : Formalism.FourierDecayAlt.P.ptie_levTransportHer_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:57:08.660755+00:00
-- url     : https://prove2.me/theorems/4dccb430-8351-5d35-a445-f96a89e1a953
-- title:
--   P: ptie lev Transport Her of
-- statement:
--   The P construction uses the ptie lev Transport Her of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PtieLevTransportHerOf.lean#L383-L384
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PtieLevTransportHerOf.lean#L383-L384

import Definitions.hex_66.hex_48.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelTransport
import Definitions.hex_68.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermMulVecMulVec
import Definitions.hex_3e.hex_10.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PtieLevTransportHerOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ENNReal NNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P

theorem Formalism.FourierDecayAlt.P.ptie_levTransportHer_of : Formalism.FourierDecayAlt.P.PTie.JFScale → Formalism.FourierDecayAlt.P.PTie.SliceStepHer →
    Formalism.FourierDecayAlt.P.PTie.LevTransportHer := by sorry
