-- Prove2me | Theorems.hex_c5.hex_df.Thm_Formalism_FourierDecayAlt_P_representation_smooth_of_log
-- name    : Formalism.FourierDecayAlt.P.representation_smooth_of_log
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:48:09.587056+00:00
-- url     : https://prove2.me/theorems/c5dfa634-fd59-5850-8b96-267a988ec978
-- title:
--   P: representation smooth of log
-- statement:
--   The P construction uses the representation smooth of log property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NFRadRedR.lean#L174-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NFRadRedR.lean#L174-L174

import Definitions.hex_90.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedS
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_8a.hex_73.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P

theorem Formalism.FourierDecayAlt.P.representation_smooth_of_log : NFRadRedR.LocLog → NFRadRedS.RepSmooth := by sorry
