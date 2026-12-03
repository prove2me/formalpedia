-- Prove2me | Theorems.hex_60.hex_2c.Thm_Formalism_FourierDecayAlt_P_MAx1_An_wirt_eq
-- name    : Formalism.FourierDecayAlt.P.MAx1.An.wirt_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T08:54:57.55665+00:00
-- url     : https://prove2.me/theorems/602c2960-c66a-537d-9c12-97826bfb5d8c
-- title:
--   An: wirt eq
-- statement:
--   The An construction uses the wirt eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CoordinateCommuteRaisingConstant.lean#L5936-L5937
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CoordinateCommuteRaisingConstant.lean#L5936-L5937

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_67.hex_c1.Thm_Formalism_QuantumDeterminants_WirtingerDerivatives_wirt_eq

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

theorem Formalism.FourierDecayAlt.P.MAx1.An.wirt_eq (w : M.Var r) (F : E r → ℂ) : wirt w F = fun y => WL w (fderiv ℝ F y) := by sorry
