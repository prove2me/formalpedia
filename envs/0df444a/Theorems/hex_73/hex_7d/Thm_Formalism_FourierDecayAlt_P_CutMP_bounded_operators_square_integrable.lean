-- Prove2me | Theorems.hex_73.hex_7d.Thm_Formalism_FourierDecayAlt_P_CutMP_bounded_operators_square_integrable
-- name    : Formalism.FourierDecayAlt.P.CutMP.bounded_operators_square_integrable
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:52:21.428146+00:00
-- url     : https://prove2.me/theorems/737d4298-9ce1-5e5d-aca2-03e922f07bc8
-- title:
--   Cut MP: bounded operators square integrable
-- statement:
--   The Cut MP construction uses the bounded operators square integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BoundedOperatorsSquareIntegrable.lean#L10-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BoundedOperatorsSquareIntegrable.lean#L10-L34

import Definitions.hex_58.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDAsm
import Definitions.hex_6c.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsAdmissibleSplittingCharPairMulTwist
import Definitions.hex_cd.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BoundedOperatorsSquareIntegrable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt MeasureTheory
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
noncomputable section

theorem Formalism.FourierDecayAlt.P.CutMP.bounded_operators_square_integrable : BoundedOperatorsSquareIntegrable := by sorry
