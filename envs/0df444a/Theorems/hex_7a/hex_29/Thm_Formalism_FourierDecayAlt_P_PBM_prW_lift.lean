-- Prove2me | Theorems.hex_7a.hex_29.Thm_Formalism_FourierDecayAlt_P_PBM_prW_lift
-- name    : Formalism.FourierDecayAlt.P.PBM.prW_lift
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:50:19.003822+00:00
-- url     : https://prove2.me/theorems/7a29afe6-0183-51b5-b261-9a289da73479
-- title:
--   PBM: pr W lift
-- statement:
--   The PBM construction uses the pr W lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdjugateBlockSingleLastColumn.lean#L143-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdjugateBlockSingleLastColumn.lean#L143-L154

import Definitions.hex_0e.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VectorVanishesBigCell
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_c1.hex_f8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DirectionsInParabolic
import Definitions.hex_b4.hex_7e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjugateBlockSingleLastColumn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBM
variable {k j : ℕ}

theorem Formalism.FourierDecayAlt.P.PBM.prW_lift (a u : Fin (2 * 0 + k + 1) → ℂ) :
    D.prW k (j + 0) (liftVec k j 0 a) (liftVec k j 0 u) = liftVec k j 0 (D.prW k 0 a u) := by sorry
