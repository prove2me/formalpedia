-- Prove2me | Theorems.hex_5f.hex_fa.Thm_Formalism_FourierDecayAlt_P_CutMP_inverse_mul_regular_element
-- name    : Formalism.FourierDecayAlt.P.CutMP.inverse_mul_regular_element
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T18:10:56.009008+00:00
-- url     : https://prove2.me/theorems/5ffa63b2-1cec-57ba-9d69-7b8bf153674d
-- title:
--   Cut MP: inverse mul regular element
-- statement:
--   The Cut MP construction uses the inverse mul regular element property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MirrorResidueSplittingHolds.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MirrorResidueSplittingHolds.lean#L13-L18

import Definitions.hex_b3.hex_a3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHat
import Definitions.hex_6c.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsAdmissibleSplittingCharPairMulTwist
import Definitions.hex_69.hex_25.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MirrorResidueSplittingHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.R.LevelData Formalism.FourierDecayAlt.P.RuleGD
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
noncomputable section
variable {P : M.Par} {L : LevelData (A P (DQ P)) P.r}

theorem Formalism.FourierDecayAlt.P.CutMP.inverse_mul_regular_element {y : ℂ} (hy : RegY P y) : xInvM P y * xA P (DQ P) y = 1 := by sorry
