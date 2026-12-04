-- Prove2me | Theorems.hex_59.hex_26.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_w_mul_single
-- name    : Formalism.FourierDecayAlt.P.LevelPointCoordinates.w_mul_single
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:34:44.262022+00:00
-- url     : https://prove2.me/theorems/59267a24-7861-5650-b4ca-2cdee8250693
-- title:
--   Level Point Coordinates: w mul single
-- statement:
--   The Level Point Coordinates construction uses the w mul single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdjointCornerScaledSingleComm.lean#L277-L284
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdjointCornerScaledSingleComm.lean#L277-L284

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

theorem Formalism.FourierDecayAlt.P.LevelPointCoordinates.w_mul_single {n : ℕ} (x y : Fin n) : G.wMat n * Matrix.single x y (1 : ℂ) = Matrix.single x.rev y 1 := by sorry
