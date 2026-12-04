-- Prove2me | Theorems.hex_d4.hex_24.Thm_Formalism_FourierDecayAlt_P_word_smooth_partial_bessel
-- name    : Formalism.FourierDecayAlt.P.word_smooth_partial_bessel
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:38:20.09812+00:00
-- url     : https://prove2.me/theorems/d42432ed-4d5b-5f90-891d-ac20a724ccbe
-- title:
--   P: word smooth partial bessel
-- statement:
--   The P construction uses the word smooth partial bessel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/WordSmoothPartialBessel.lean#L6-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/WordSmoothPartialBessel.lean#L6-L6

import Definitions.hex_79.hex_1f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordSmoothPartialBesselInduction
import Definitions.hex_7e.hex_90.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ProperDomP
import Definitions.hex_26.hex_3d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordSmoothPartialBessel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P

theorem Formalism.FourierDecayAlt.P.word_smooth_partial_bessel : CutHB.WordSmooth := by sorry
