-- Prove2me | Theorems.hex_6e.hex_bc.Thm_Formalism_FourierDecayAlt_P_MAx1_An_wirt_diff
-- name    : Formalism.FourierDecayAlt.P.MAx1.An.wirt_diff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T08:54:43.784508+00:00
-- url     : https://prove2.me/theorems/6ebcb376-99d6-5039-9f3b-fef1f33b5fdb
-- title:
--   An: wirt diff
-- statement:
--   The An construction uses the wirt diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CoordinateCommuteRaisingConstant.lean#L5960-L5962
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CoordinateCommuteRaisingConstant.lean#L5960-L5962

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

theorem Formalism.FourierDecayAlt.P.MAx1.An.wirt_diff {f : Qp r TT → ℂ} (hf : f ∈ smSub r TT) (v : M.Var r) {x : E r} (hx : x ∈ Qset r TT) :
    DifferentiableAt ℝ (wirt v (ext f)) x := by sorry
