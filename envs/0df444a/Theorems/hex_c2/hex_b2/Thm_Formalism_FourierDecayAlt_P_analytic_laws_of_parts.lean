-- Prove2me | Theorems.hex_c2.hex_b2.Thm_Formalism_FourierDecayAlt_P_analytic_laws_of_parts
-- name    : Formalism.FourierDecayAlt.P.analytic_laws_of_parts
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T08:53:49.801449+00:00
-- url     : https://prove2.me/theorems/c2b20a7b-eb63-5086-9846-70d32a081e4e
-- title:
--   P: analytic laws of parts
-- statement:
--   The P construction uses the analytic laws of parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CoordinateCommuteRaisingConstant.lean#L6079-L6081
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CoordinateCommuteRaisingConstant.lean#L6079-L6081

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt MAx1.An
open scoped ComplexConjugate

theorem Formalism.FourierDecayAlt.P.analytic_laws_of_parts : Formalism.FourierDecayAlt.MA.AnLawsOfParts := by sorry
