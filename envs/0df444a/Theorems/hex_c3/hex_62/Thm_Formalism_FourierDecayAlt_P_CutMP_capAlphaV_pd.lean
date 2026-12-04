-- Prove2me | Theorems.hex_c3.hex_62.Thm_Formalism_FourierDecayAlt_P_CutMP_capAlphaV_pd
-- name    : Formalism.FourierDecayAlt.P.CutMP.capAlphaV_pd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:52:38.634439+00:00
-- url     : https://prove2.me/theorems/c36231bf-45bb-51a0-adda-13f723fd3c66
-- title:
--   Cut MP: cap Alpha V pd
-- statement:
--   The Cut MP construction uses the cap Alpha V pd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDCapARep.lean#L80-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDCapARep.lean#L80-L87

import Definitions.hex_2b.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapAGrp
import Definitions.hex_00.hex_27.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatQMinOp
import Definitions.hex_84.hex_7f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapARep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
open Matrix Formalism.FourierDecayAlt.P.PartialDerivativeAlgebra
noncomputable section

theorem Formalism.FourierDecayAlt.P.CutMP.capAlphaV_pd (k r : ℕ) (B : Fin r → Fin (2 * r + k + 1)) : U.IsPolyDeg r (capAlphaV k r B) := by sorry
