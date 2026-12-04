-- Prove2me | Theorems.hex_bf.hex_0a.Thm_Formalism_FourierDecayAlt_P_analytic_commutation
-- name    : Formalism.FourierDecayAlt.P.analytic_commutation
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T08:54:49.549192+00:00
-- url     : https://prove2.me/theorems/bf0a2ad5-5413-574b-8ff5-364de1d03d46
-- title:
--   P: analytic commutation
-- statement:
--   The P construction uses the analytic commutation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CoordinateCommuteRaisingConstant.lean#L6052-L6062
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CoordinateCommuteRaisingConstant.lean#L6052-L6062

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

theorem Formalism.FourierDecayAlt.P.analytic_commutation : Formalism.FourierDecayAlt.MA.AnComm := by sorry
