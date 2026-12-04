-- Prove2me | Theorems.hex_be.hex_fd.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_single_mul_w
-- name    : Formalism.FourierDecayAlt.P.LevelPointCoordinates.single_mul_w
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:32:08.652497+00:00
-- url     : https://prove2.me/theorems/befdfc46-3742-51e9-a06f-363a329ea668
-- title:
--   Level Point Coordinates: single mul w
-- statement:
--   The Level Point Coordinates construction uses the single mul w property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdjointCornerScaledSingleComm.lean#L286-L293
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdjointCornerScaledSingleComm.lean#L286-L293

import Definitions.hex_ce.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UpperMinorOfLevelPoint
import Definitions.hex_da.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointCornerScaledSingleComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LevelPointCoordinates
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k r j : ℕ}

theorem Formalism.FourierDecayAlt.P.LevelPointCoordinates.single_mul_w {n : ℕ} (x y : Fin n) : Matrix.single x y (1 : ℂ) * G.wMat n = Matrix.single x y.rev 1 := by sorry
