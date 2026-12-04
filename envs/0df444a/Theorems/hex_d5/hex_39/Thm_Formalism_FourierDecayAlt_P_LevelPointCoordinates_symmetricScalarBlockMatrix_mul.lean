-- Prove2me | Theorems.hex_d5.hex_39.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_symmetricScalarBlockMatrix_mul
-- name    : Formalism.FourierDecayAlt.P.LevelPointCoordinates.symmetricScalarBlockMatrix_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:34:46.842001+00:00
-- url     : https://prove2.me/theorems/d53928b8-3919-5990-817a-fe16b570c528
-- title:
--   Level Point Coordinates: symmetric Scalar Block Matrix mul
-- statement:
--   The Level Point Coordinates construction uses the symmetric Scalar Block Matrix mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdjointCornerScaledSingleComm.lean#L184-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdjointCornerScaledSingleComm.lean#L184-L189

import Definitions.hex_ce.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UpperMinorOfLevelPoint
import Definitions.hex_da.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointCornerScaledSingleComm
import Theorems.hex_95.hex_aa.Thm_Formalism_FourierDecayAlt_P_Ux2_symmetricScalarBlockMatrix_mul
import Theorems.hex_ce.hex_53.Thm_Formalism_FourierDecayAlt_P_Ux3_symmetricScalarBlockMatrix_mul
import Theorems.hex_31.hex_46.Thm_Formalism_FourierDecayAlt_P_Ux4_symmetricScalarBlockMatrix_mul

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
variable {j : ℕ}

theorem Formalism.FourierDecayAlt.P.LevelPointCoordinates.symmetricScalarBlockMatrix_mul {p s : ℕ} (A A' : Matrix (Fin p) (Fin p) ℂ) (B B' : Matrix (Fin p) (Fin s) ℂ)
    (C C' : Matrix (Fin s) (Fin p) ℂ) (D D' : Matrix (Fin s) (Fin s) ℂ) :
    U.blk2 A B C D * U.blk2 A' B' C' D' = U.blk2 (A * A' + B * C') (A * B' + B * D') (C * A' + D * C') (C * B' + D * D') := by sorry
