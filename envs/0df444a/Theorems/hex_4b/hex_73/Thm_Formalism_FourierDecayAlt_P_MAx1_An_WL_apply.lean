-- Prove2me | Theorems.hex_4b.hex_73.Thm_Formalism_FourierDecayAlt_P_MAx1_An_WL_apply
-- name    : Formalism.FourierDecayAlt.P.MAx1.An.WL_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T08:54:55.525437+00:00
-- url     : https://prove2.me/theorems/4b73fb12-d08b-5a0c-a11a-1ac4eb7aff91
-- title:
--   An: WL apply
-- statement:
--   The An construction uses the WL apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CoordinateCommuteRaisingConstant.lean#L5931-L5934
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CoordinateCommuteRaisingConstant.lean#L5931-L5934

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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx1 Formalism.FourierDecayAlt.P.MAx1.An
open Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt
open scoped ComplexConjugate
noncomputable section
variable {r : ℕ} {TT : ℝ}

theorem Formalism.FourierDecayAlt.P.MAx1.An.WL_apply (w : M.Var r) (L : E r →L[ℝ] ℂ) :
    WL w L = (1 / 2 : ℂ) * (L (dirE w) + sg w * L (Complex.I • dirE w)) := by sorry
