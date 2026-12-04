-- Prove2me | Theorems.hex_7b.hex_43.Thm_Formalism_FourierDecayAlt_P_MAx1_An_euler_euler
-- name    : Formalism.FourierDecayAlt.P.MAx1.An.euler_euler
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T08:54:35.552819+00:00
-- url     : https://prove2.me/theorems/7b43a8b4-3ad6-589c-9fa0-91c1ad3aa35e
-- title:
--   An: euler euler
-- statement:
--   The An construction uses the euler euler property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CoordinateCommuteRaisingConstant.lean#L5967-L5975
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CoordinateCommuteRaisingConstant.lean#L5967-L5975

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext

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

theorem Formalism.FourierDecayAlt.P.MAx1.An.euler_euler (v w : M.Var r) (f : SmQ r TT) (q : Qp r TT) :
    ((eulerQ v (eulerQ w f) : SmQ r TT) : Qp r TT → ℂ) q =
      coordE v q.1 * ((if v = w then 1 else 0) * wirt w (ext (f : Qp r TT → ℂ)) q.1 +
        coordE w q.1 * wirt v (wirt w (ext (f : Qp r TT → ℂ))) q.1) := by sorry
