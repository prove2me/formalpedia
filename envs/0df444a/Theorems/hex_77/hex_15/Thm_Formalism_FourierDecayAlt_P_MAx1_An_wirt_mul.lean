-- Prove2me | Theorems.hex_77.hex_15.Thm_Formalism_FourierDecayAlt_P_MAx1_An_wirt_mul
-- name    : Formalism.FourierDecayAlt.P.MAx1.An.wirt_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T08:14:06.495883+00:00
-- url     : https://prove2.me/theorems/7715bf67-b04d-5958-9683-65f35784f1c3
-- title:
--   An: wirt mul
-- statement:
--   The An construction uses the wirt mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CoordinateCommuteRaisingConstant.lean#L5822-L5827
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CoordinateCommuteRaisingConstant.lean#L5822-L5827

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

theorem Formalism.FourierDecayAlt.P.MAx1.An.wirt_mul (v : M.Var r) {F G : E r → ℂ} {x : E r} (hF : DifferentiableAt ℝ F x)
    (hG : DifferentiableAt ℝ G x) :
    wirt v (fun y => F y * G y) x = wirt v F x * G x + F x * wirt v G x := by sorry
