-- Prove2me | Theorems.hex_9f.hex_86.Thm_Formalism_FourierDecayAlt_P_level_form_sesquilinear_moderate
-- name    : Formalism.FourierDecayAlt.P.level_form_sesquilinear_moderate
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T14:21:03.221834+00:00
-- url     : https://prove2.me/theorems/9f86051a-1e31-56e0-933d-8d65d5405ef0
-- title:
--   P: level form sesquilinear moderate
-- statement:
--   The P construction uses the level form sesquilinear moderate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PositiveDensityModerateGrowth.lean#L1088-L1092
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PositiveDensityModerateGrowth.lean#L1088-L1092

import Definitions.hex_56.hex_52.Def_Formalism_HermitianCurvature_StatementJC
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_1b.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveDensityModerateGrowth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt.P.JCx2 Formalism.FourierDecayAlt.P.BetaSesquilinearity Formalism.FourierDecayAlt.P.JCx4

theorem Formalism.FourierDecayAlt.P.level_form_sesquilinear_moderate : Formalism.FourierDecayAlt.JC.FormLevSesqMM := by sorry
